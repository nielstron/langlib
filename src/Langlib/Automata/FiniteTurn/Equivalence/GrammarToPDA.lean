module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Definition
public import Langlib.Grammars.Ultralinear.Definition
public import Langlib.Grammars.ContextFree.UnrestrictedCharacterization
public import Langlib.Classes.Linear.Pumping.Spine
public import Langlib.Classes.Linear.Basics.Map
public import Langlib.Classes.ContextFree.Closure.IntersectionRegular
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
@[expose]
public section

/-! # Ultralinear (and Linear) Grammars to Finite-Turn (and `1`-Turn) PDAs

Given any context-free grammar `g : grammar T` with `[Fintype g.nt] [Fintype T]`, we build a
pushdown automaton `pdaOfUltralinear g` that:
- executes linear rules `A → u B v` by emitting `u` directly from finite control while
  pushing `v` onto the stack (a `0`-turn `up` move),
- executes terminal rules `A → w` by pushing `w` and switching to the `.pop` phase, and
- executes multi-nonterminal rules `A → α` by pushing `α` and switching to `.pop`, which
  matches terminal symbols on the stack and re-enters `.active B` whenever a lower-rank
  nonterminal `B` is popped.

When `grammar_ultralinear_rank k g` holds, `pdaOfUltralinear g` accepts `grammar_language g`
in at most `turnBound (maxRuleLen g) k` turns — and for `k = 0` (`grammar_linear g`),
`turnBound D 0 = 1`, yielding a **`1`-turn PDA**!
-/

open PDA Relation

section GrammarToPDA

variable {T : Type}

/-! ## Step-Counted Splitting for `CF_derivesIn` -/

/-- Any `n`-step `CF_derivesIn` from `xs ++ ys` splits into an `n₁`-step derivation from `xs`
and an `n₂`-step derivation from `ys` with `n₁ + n₂ = n`. -/
public lemma cf_derivesIn_append_inv {g : CF_grammar T} {n : ℕ}
    {xs ys zs : List (symbol T g.nt)}
    (h : CF_derivesIn g n (xs ++ ys) zs) :
    ∃ (zs₁ zs₂ : List (symbol T g.nt)) (n₁ n₂ : ℕ),
      n₁ + n₂ = n ∧ zs = zs₁ ++ zs₂ ∧
      CF_derivesIn g n₁ xs zs₁ ∧ CF_derivesIn g n₂ ys zs₂ := by
  generalize hw : xs ++ ys = w₀ at h
  induction h with
  | refl =>
      exact ⟨xs, ys, 0, 0, rfl, hw.symm, .refl _, .refl _⟩
  | @tail n₀ _ w_mid w_end _ htran ih =>
      obtain ⟨zs₁, zs₂, n₁, n₂, hn_sum, rfl, hd₁, hd₂⟩ := ih hw
      rcases htran with ⟨r, c, d, hr, hbef, rfl⟩
      by_cases hlt : c.length < zs₁.length
      · have hc_pref : c = zs₁.take c.length := by
          have h1 := congrArg (List.take c.length) hbef
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at h1
          rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length] at h1
          exact h1.symm
        set rest := zs₁.drop c.length
        have hzs₁_split : zs₁ = c ++ rest := by
          rw [hc_pref]; exact (List.take_append_drop c.length zs₁).symm
        have hrest_ne : rest ≠ [] := by
          intro he
          have : zs₁.length = c.length := by rw [hzs₁_split, he]; simp
          omega
        obtain ⟨hd_r, tl_r, hrest_cons⟩ := List.exists_cons_of_ne_nil hrest_ne
        have h_cancel : hd_r :: (tl_r ++ zs₂) = symbol.nonterminal r.1 :: d := by
          have hbef' : c ++ (hd_r :: tl_r ++ zs₂) = c ++ ([symbol.nonterminal r.1] ++ d) := by
            calc c ++ (hd_r :: tl_r ++ zs₂)
                = (c ++ rest) ++ zs₂ := by rw [hrest_cons]; simp [List.append_assoc]
              _ = zs₁ ++ zs₂ := by rw [← hzs₁_split]
              _ = c ++ ([symbol.nonterminal r.1] ++ d) := by simpa [List.append_assoc] using hbef
          simpa using List.append_cancel_left hbef'
        obtain ⟨hhd, htl⟩ := List.cons.inj h_cancel
        refine ⟨c ++ r.2 ++ tl_r, zs₂, n₁ + 1, n₂, by omega, ?_, ?_, hd₂⟩
        · simp [← htl, List.append_assoc]
        · refine hd₁.tail ⟨r, c, tl_r, hr, ?_, rfl⟩
          rw [hzs₁_split, hrest_cons, hhd]
          simp [List.append_assoc]
      · have hle : zs₁.length ≤ c.length := Nat.le_of_not_lt hlt
        have hzs₁_pref : zs₁ = c.take zs₁.length := by
          have h1 := congrArg (List.take zs₁.length) hbef
          rw [List.take_left] at h1
          rw [List.append_assoc, List.take_append_of_le_length hle] at h1
          exact h1
        set c' := c.drop zs₁.length
        have hc_split : c = zs₁ ++ c' := by
          rw [hzs₁_pref]; exact (List.take_append_drop zs₁.length c).symm
        have hzs₂_eq : zs₂ = c' ++ [symbol.nonterminal r.1] ++ d := by
          have hbef' : zs₁ ++ zs₂ = zs₁ ++ (c' ++ [symbol.nonterminal r.1] ++ d) := by
            rw [hbef, hc_split]; simp [List.append_assoc]
          exact List.append_cancel_left hbef'
        refine ⟨zs₁, c' ++ r.2 ++ d, n₁, n₂ + 1, by omega, ?_, hd₁, ?_⟩
        · rw [hc_split]; simp [List.append_assoc]
        · exact hd₂.tail ⟨r, c', d, hr, hzs₂_eq, rfl⟩

private lemma cf_derivesIn_terminals_aux {g : CF_grammar T} {n : ℕ} {u : List T}
    {w₀ z : List (symbol T g.nt)}
    (h : CF_derivesIn g n w₀ z) (hu : w₀ = u.map symbol.terminal) :
    n = 0 ∧ z = u.map symbol.terminal := by
  induction h with
  | refl => exact ⟨rfl, hu⟩
  | @tail n₀ _ w_mid w_end _ htran ih =>
      obtain ⟨_, hw_mid⟩ := ih hu
      rcases htran with ⟨r, c, d, _, hbef, _⟩
      have hmem : symbol.nonterminal r.1 ∈ u.map (symbol.terminal (N := g.nt)) := by
        rw [← hw_mid, hbef]; simp
      simp [List.mem_map] at hmem

/-- A terminal list admits only `0`-step `CF_derivesIn` derivations. -/
public lemma cf_derivesIn_terminals_eq {g : CF_grammar T} {n : ℕ} {u : List T}
    {z : List (symbol T g.nt)}
    (h : CF_derivesIn g n (u.map symbol.terminal) z) :
    n = 0 ∧ z = u.map symbol.terminal :=
  cf_derivesIn_terminals_aux h rfl

/-- Every symbol list equal to `w.map terminal` following an append is a mapped word split. -/
public lemma map_terminal_eq_append_inv {N : Type} {w : List T}
    {zs₁ zs₂ : List (symbol T N)}
    (h : w.map symbol.terminal = zs₁ ++ zs₂) :
    ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
      zs₁ = w₁.map symbol.terminal ∧ zs₂ = w₂.map symbol.terminal := by
  have h1 : ∀ x ∈ zs₁, ∃ t, x = symbol.terminal t := by
    intro x hx
    have hm : x ∈ w.map (symbol.terminal (N := N)) := by rw [h]; exact List.mem_append_left _ hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨t, rfl⟩
  have h2 : ∀ x ∈ zs₂, ∃ t, x = symbol.terminal t := by
    intro x hx
    have hm : x ∈ w.map (symbol.terminal (N := N)) := by rw [h]; exact List.mem_append_right _ hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨t, rfl⟩
  obtain ⟨w₁, rfl⟩ := eq_map_terminal_of_all h1
  obtain ⟨w₂, rfl⟩ := eq_map_terminal_of_all h2
  have hinj : Function.Injective (symbol.terminal (T := T) (N := N)) :=
    fun _ _ hab => by cases hab; rfl
  refine ⟨w₁, w₂, hinj.list_map (by simpa [List.map_append] using h), rfl, rfl⟩

/-! ## Deterministic Rule-Output Classifier -/

/-- Structural classification of a rule's RHS symbol list. -/
public inductive RuleShape (T N : Type) where
  | termOnly (w : List T)
  | linear1 (u : List T) (B : N) (v : List T)
  | general (s : List (symbol T N))

/-- Classify any symbol list into `RuleShape T N`. -/
public def classifyOutput {N : Type} : List (symbol T N) → RuleShape T N
  | [] => .termOnly []
  | symbol.terminal a :: rest =>
      match classifyOutput rest with
      | .termOnly w => .termOnly (a :: w)
      | .linear1 u B v => .linear1 (a :: u) B v
      | .general _ => .general (symbol.terminal a :: rest)
  | symbol.nonterminal B :: rest =>
      match classifyOutput rest with
      | .termOnly v => .linear1 [] B v
      | .linear1 _ _ _ => .general (symbol.nonterminal B :: rest)
      | .general _ => .general (symbol.nonterminal B :: rest)

public lemma classifyOutput_map_terminal {N : Type} (w : List T) :
    classifyOutput (w.map (symbol.terminal (N := N))) = .termOnly w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [classifyOutput, ih]

public lemma classifyOutput_linear1 {N : Type} (u : List T) (B : N) (v : List T) :
    classifyOutput (u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal) =
      .linear1 u B v := by
  induction u with
  | nil =>
      simp [classifyOutput, classifyOutput_map_terminal]
  | cons a u ih =>
      simp only [List.map_cons, List.cons_append, classifyOutput]
      rw [ih]

public lemma not_linear_output_of_classify_general {N : Type} {s s' : List (symbol T N)}
    (h : classifyOutput s = .general s') : ¬ linear_output s := by
  rintro (hterm | ⟨u, B, v, rfl⟩)
  · obtain ⟨w, rfl⟩ := eq_map_terminal_of_all hterm
    rw [classifyOutput_map_terminal] at h
    cases h
  · rw [classifyOutput_linear1] at h
    cases h

public lemma classifyOutput_spec {N : Type} (s : List (symbol T N)) :
    match classifyOutput s with
    | .termOnly w => s = w.map symbol.terminal
    | .linear1 u B v =>
        s = u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal
    | .general s' => s = s' ∧ ¬ linear_output s := by
  induction s with
  | nil => rfl
  | cons sym rest ih =>
      cases sym with
      | terminal a =>
          cases hrest : classifyOutput rest with
          | termOnly w =>
              rw [hrest] at ih
              have hc : classifyOutput (symbol.terminal a :: rest) = .termOnly (a :: w) := by
                simp [classifyOutput, hrest]
              rw [hc]; simp [ih]
          | linear1 u B v =>
              rw [hrest] at ih
              have hc : classifyOutput (symbol.terminal a :: rest) = .linear1 (a :: u) B v := by
                simp [classifyOutput, hrest]
              rw [hc]; simp [ih]
          | general s' =>
              have hc : classifyOutput (symbol.terminal a :: rest) =
                  .general (symbol.terminal a :: rest) := by
                simp [classifyOutput, hrest]
              rw [hc]
              exact ⟨rfl, not_linear_output_of_classify_general hc⟩
      | nonterminal B =>
          cases hrest : classifyOutput rest with
          | termOnly v =>
              rw [hrest] at ih
              have hc : classifyOutput (symbol.nonterminal B :: rest) = .linear1 [] B v := by
                simp [classifyOutput, hrest]
              rw [hc]; simp [ih]
          | linear1 u C v =>
              have hc : classifyOutput (symbol.nonterminal B :: rest) =
                  .general (symbol.nonterminal B :: rest) := by
                simp [classifyOutput, hrest]
              rw [hc]
              exact ⟨rfl, not_linear_output_of_classify_general hc⟩
          | general s' =>
              have hc : classifyOutput (symbol.nonterminal B :: rest) =
                  .general (symbol.nonterminal B :: rest) := by
                simp [classifyOutput, hrest]
              rw [hc]
              exact ⟨rfl, not_linear_output_of_classify_general hc⟩

/-! ## Turn Bound Arithmetic -/

/-- Half-turn auxiliary bound: `turnBound D r = 2 * halfBound D r + 1` is always odd. -/
public def halfBound (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => D * (halfBound D r + 1)

/-- Number of turns bounding a rank-`r` ultralinear grammar with max rule length `D`.
Note `turnBound D 0 = 1`. -/
public def turnBound (D r : ℕ) : ℕ :=
  2 * halfBound D r + 1

@[simp]
public theorem turnBound_zero (D : ℕ) : turnBound D 0 = 1 := rfl

public theorem turnBound_mod_two (D r : ℕ) : turnBound D r % 2 = 1 := by
  unfold turnBound
  omega

public theorem phaseAfter_turnBound (D r : ℕ) :
    phaseAfter true (turnBound D r) = false :=
  phaseAfter_odd true (turnBound_mod_two D r)

/-! ## The Automaton `pdaOfUltralinear` -/

/-- Finite control states of `pdaOfUltralinear g`. -/
public inductive ULState (g : grammar T) where
  | active (A : g.nt)
  | emit (rIdx : Fin g.rules.length) (pos : Fin (maxRuleLen g + 1))
  | pop
  | accept

public def ulStateEquiv (g : grammar T) :
    ULState g ≃ (g.nt ⊕ (Fin g.rules.length × Fin (maxRuleLen g + 1)) ⊕ Bool) where
  toFun
    | .active A => Sum.inl A
    | .emit rIdx pos => Sum.inr (Sum.inl (rIdx, pos))
    | .pop => Sum.inr (Sum.inr false)
    | .accept => Sum.inr (Sum.inr true)
  invFun
    | Sum.inl A => .active A
    | Sum.inr (Sum.inl (rIdx, pos)) => .emit rIdx pos
    | Sum.inr (Sum.inr false) => .pop
    | Sum.inr (Sum.inr true) => .accept
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with A | ⟨rIdx, pos⟩ | (_ | _) <;> rfl

instance (g : grammar T) [Fintype g.nt] : Fintype (ULState g) :=
  Fintype.ofEquiv _ (ulStateEquiv g).symm

public def symbolEquivSum (T N : Type) : symbol T N ≃ (T ⊕ N) where
  toFun
    | .terminal t => Sum.inl t
    | .nonterminal n => Sum.inr n
  invFun
    | Sum.inl t => .terminal t
    | Sum.inr n => .nonterminal n
  left_inv s := by cases s <;> rfl
  right_inv x := by cases x <;> rfl

instance {N : Type} [Fintype T] [Fintype N] : Fintype (symbol T N) :=
  Fintype.ofEquiv _ (symbolEquivSum T N).symm

/-- Stack alphabet of `pdaOfUltralinear g`: `none` is the bottom-of-stack marker,
`some sym` is a pending terminal or lower-rank nonterminal. -/
public abbrev ULStack (g : grammar T) : Type :=
  Option (symbol T g.nt)

/-- Action of rule `idx` when triggered from `.active` on top-of-stack `Z`. -/
public def activeRuleStep (g : grammar T) (idx : Fin g.rules.length) (Z : ULStack g) :
    ULState g × List (ULStack g) :=
  match classifyOutput g.rules[idx.val].output_string with
  | .termOnly w => (.pop, w.map (fun t => some (symbol.terminal t)) ++ [Z])
  | .linear1 _ _ v =>
      (.emit idx ⟨0, Nat.zero_lt_succ _⟩,
        v.map (fun t => some (symbol.terminal t)) ++ [Z])
  | .general s => (.pop, s.map some ++ [Z])

open Classical in
/-- Input-reading transitions of `pdaOfUltralinear g` (non-dependent `match`). -/
public noncomputable def ulTrans (g : grammar T) :
    ULState g → T → ULStack g → Set (ULState g × List (ULStack g))
  | .emit idx pos, a, Z =>
      match classifyOutput g.rules[idx.val].output_string with
      | .linear1 u _ _ =>
          if hpos : pos.val < u.length then
            if hlen : pos.val + 1 < maxRuleLen g + 1 then
              if u[pos.val] = a then {(.emit idx ⟨pos.val + 1, hlen⟩, [Z])} else ∅
            else ∅
          else ∅
      | _ => ∅
  | .pop, a, some (symbol.terminal b) =>
      if b = a then {(.pop, [])} else ∅
  | _, _, _ => ∅

/-- ε-transitions of `pdaOfUltralinear g`. -/
public def ulEps (g : grammar T) :
    ULState g → ULStack g → Set (ULState g × List (ULStack g))
  | .active A, Z =>
      { sδ | ∃ idx : Fin g.rules.length,
          g.rules[idx.val].input_N = A ∧ sδ = activeRuleStep g idx Z }
  | .emit idx pos, Z =>
      match classifyOutput g.rules[idx.val].output_string with
      | .linear1 u B _ =>
          if pos.val = u.length then {(.active B, [Z])} else ∅
      | _ => ∅
  | .pop, some (symbol.nonterminal B) => {(.active B, [])}
  | .pop, none => {(.accept, [none])}
  | _, _ => ∅

/-- Finite-turn PDA simulating an ultralinear (or linear) grammar `g`. -/
public noncomputable def pdaOfUltralinear [Fintype T] (g : grammar T) [Fintype g.nt] :
    PDA (ULState g) T (ULStack g) where
  initial_state := .active g.initial
  start_symbol := none
  final_states := {.accept}
  transition_fun := ulTrans g
  transition_fun' := ulEps g
  finite q a Z := by
    classical
    cases q with
    | emit idx pos =>
        dsimp [ulTrans]
        split <;> try exact Set.toFinite _
        split_ifs <;> exact Set.toFinite _
    | pop =>
        cases Z with
        | none => dsimp [ulTrans]; exact Set.toFinite _
        | some sym =>
            cases sym with
            | terminal b => dsimp [ulTrans]; split_ifs <;> exact Set.toFinite _
            | nonterminal _ => dsimp [ulTrans]; exact Set.toFinite _
    | active _ => dsimp [ulTrans]; exact Set.toFinite _
    | accept => dsimp [ulTrans]; exact Set.toFinite _
  finite' q Z := by
    cases q with
    | active A =>
        refine ((Set.finite_univ (α := Fin g.rules.length)).image
          (fun idx => activeRuleStep g idx Z)).subset ?_
        rintro _ ⟨idx, -, rfl⟩
        exact ⟨idx, Set.mem_univ _, rfl⟩
    | emit idx pos =>
        dsimp [ulEps]
        split <;> try exact Set.toFinite _
        split_ifs <;> exact Set.toFinite _
    | pop =>
        cases Z with
        | none => dsimp [ulEps]; exact Set.toFinite _
        | some sym =>
            cases sym <;> (dsimp [ulEps]; exact Set.toFinite _)
    | accept => dsimp [ulEps]; exact Set.toFinite _

/-! ## Soundness (`pdaOfUltralinear g → grammar_language g`) -/

/-- Decode the stack contents above the first `none` bottom marker. -/
public def decodeULStack {g : grammar T} : List (ULStack g) → List (symbol T g.nt)
  | [] => []
  | none :: _ => []
  | some sym :: rest => sym :: decodeULStack rest

@[simp]
public lemma decodeULStack_map_some {g : grammar T} (s : List (symbol T g.nt))
    (stk : List (ULStack g)) :
    decodeULStack (s.map some ++ stk) = s ++ decodeULStack stk := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [decodeULStack, ih]

@[simp]
public lemma decodeULStack_map_term {g : grammar T} (w : List T)
    (stk : List (ULStack g)) :
    decodeULStack (w.map (fun t => (some (symbol.terminal t) : ULStack g)) ++ stk) =
      w.map symbol.terminal ++ decodeULStack stk := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [decodeULStack, ih]

/-- Sentential form represented by a configuration of `pdaOfUltralinear g`. -/
public def ulConfSymbols [Fintype T] {g : grammar T} [Fintype g.nt]
    (c : conf (pdaOfUltralinear g)) : List (symbol T g.nt) :=
  match c.state with
  | .active A => [symbol.nonterminal A] ++ decodeULStack c.stack
  | .emit idx pos =>
      match classifyOutput g.rules[idx.val].output_string with
      | .linear1 u B _ =>
          (u.drop pos.val).map symbol.terminal ++ [symbol.nonterminal B] ++ decodeULStack c.stack
      | _ => decodeULStack c.stack
  | .pop => decodeULStack c.stack
  | .accept => []

private lemma ulSound_step [Fintype T] {g : grammar T} [Fintype g.nt]
    (hcf : grammar_context_free g) {w : List T}
    {c₁ c₂ : conf (pdaOfUltralinear g)}
    (hinv : ∃ pref : List T, w = pref ++ c₁.input ∧
      grammar_derives g [symbol.nonterminal g.initial]
        (pref.map symbol.terminal ++ ulConfSymbols c₁))
    (hstep : (pdaOfUltralinear g).Reaches₁ c₁ c₂) :
    ∃ pref' : List T, w = pref' ++ c₂.input ∧
      grammar_derives g [symbol.nonterminal g.initial]
        (pref'.map symbol.terminal ++ ulConfSymbols c₂) := by
  classical
  obtain ⟨pref, hw, hder⟩ := hinv
  rcases c₁ with ⟨st₁, inp₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at hstep
  · rcases reaches₁_push hstep with ⟨a, y, st₂, β, rfl, rfl, ht⟩ | ⟨st₂, β, rfl, ht⟩
    · cases st₁ with
      | emit idx pos =>
          change (st₂, β) ∈ ulTrans g (.emit idx pos) a Z at ht
          dsimp only [ulTrans] at ht
          cases hcls : classifyOutput g.rules[idx.val].output_string with
          | termOnly w₀ => rw [hcls] at ht; exact False.elim ht
          | linear1 u B v =>
              rw [hcls] at ht
              dsimp only at ht
              split_ifs at ht with hpos hlen hua
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
                rcases ht with ⟨rfl, rfl⟩
                refine ⟨pref ++ [a], by simp [hw, List.append_assoc], ?_⟩
                have hdrop : u.drop pos.val = a :: u.drop (pos.val + 1) := by
                  rw [← hua]
                  exact List.drop_eq_getElem_cons hpos
                have hcs1 : ulConfSymbols (g := g)
                    ⟨.emit idx pos, a :: y, Z :: α⟩ =
                    (u.drop pos.val).map symbol.terminal ++ [symbol.nonterminal B] ++
                      decodeULStack (Z :: α) := by
                  simp only [ulConfSymbols, hcls]
                have hcs2 : ulConfSymbols (g := g)
                    ⟨.emit idx ⟨pos.val + 1, hlen⟩, y, [Z] ++ α⟩ =
                    (u.drop (pos.val + 1)).map symbol.terminal ++ [symbol.nonterminal B] ++
                      decodeULStack (Z :: α) := by
                  simp only [ulConfSymbols, hcls, List.singleton_append]
                rw [hcs1, hdrop] at hder
                rw [hcs2]
                simpa [List.map_append, List.append_assoc] using hder
              · exact False.elim ht
              · exact False.elim ht
              · exact False.elim ht
          | general s' => rw [hcls] at ht; exact False.elim ht
      | pop =>
          change (st₂, β) ∈ ulTrans g .pop a Z at ht
          rcases Z with _ | ⟨b | B⟩
          · exact False.elim ht
          · dsimp only [ulTrans] at ht
            split_ifs at ht with hba
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl⟩
              subst hba
              refine ⟨pref ++ [b], by simp [hw, List.append_assoc], ?_⟩
              simpa [ulConfSymbols, decodeULStack, List.map_append, List.append_assoc] using hder
            · exact False.elim ht
          · exact False.elim ht
      | active _ => exact False.elim ht
      | accept => exact False.elim ht
    · cases st₁ with
      | active A =>
          change (st₂, β) ∈ ulEps g (.active A) Z at ht
          obtain ⟨idx, hA, heq⟩ := ht
          rw [Prod.ext_iff] at heq
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨pref, hw, ?_⟩
          have hr_mem : g.rules[idx.val] ∈ g.rules := List.getElem_mem _
          obtain ⟨hrL, hrR⟩ := hcf g.rules[idx.val] hr_mem
          have htran : grammar_transforms g
              (pref.map symbol.terminal ++ ([symbol.nonterminal A] ++ decodeULStack (Z :: α)))
              (pref.map symbol.terminal ++ g.rules[idx.val].output_string ++
                decodeULStack (Z :: α)) := by
            refine ⟨g.rules[idx.val], hr_mem, pref.map symbol.terminal,
              decodeULStack (Z :: α), ?_, rfl⟩
            rw [hrL, hrR, hA]
            simp [List.append_assoc]
          have hder' := grammar_deri_of_deri_tran hder htran
          have hspec := classifyOutput_spec g.rules[idx.val].output_string
          unfold activeRuleStep
          cases hcls : classifyOutput g.rules[idx.val].output_string with
          | termOnly w₀ =>
              rw [hcls] at hspec
              have hcs : ulConfSymbols (g := g)
                  ⟨.pop, inp₁, (w₀.map (fun t => some (symbol.terminal t)) ++ [Z]) ++ α⟩ =
                  w₀.map symbol.terminal ++ decodeULStack (Z :: α) := by
                simp [ulConfSymbols, List.append_assoc]
              rw [hcs]
              simpa [hspec, List.append_assoc] using hder'
          | linear1 u B v =>
              rw [hcls] at hspec
              have hcs : ulConfSymbols (g := g)
                  ⟨.emit idx ⟨0, Nat.zero_lt_succ _⟩, inp₁,
                    (v.map (fun t => some (symbol.terminal t)) ++ [Z]) ++ α⟩ =
                  u.map symbol.terminal ++ [symbol.nonterminal B] ++
                    (v.map symbol.terminal ++ decodeULStack (Z :: α)) := by
                simp [ulConfSymbols, hcls, List.append_assoc]
              rw [hcs]
              simpa [hspec, List.append_assoc] using hder'
          | general s' =>
              rw [hcls] at hspec
              have hcs : ulConfSymbols (g := g)
                  ⟨.pop, inp₁, (s'.map some ++ [Z]) ++ α⟩ =
                  s' ++ decodeULStack (Z :: α) := by
                simp [ulConfSymbols, List.append_assoc]
              rw [hcs]
              simpa [hspec.1, List.append_assoc] using hder'
      | emit idx pos =>
          change (st₂, β) ∈ ulEps g (.emit idx pos) Z at ht
          dsimp only [ulEps] at ht
          cases hcls : classifyOutput g.rules[idx.val].output_string with
          | termOnly w₀ => rw [hcls] at ht; exact False.elim ht
          | linear1 u B v =>
              rw [hcls] at ht
              dsimp only at ht
              split_ifs at ht with hpos
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
                rcases ht with ⟨rfl, rfl⟩
                refine ⟨pref, hw, ?_⟩
                have hdrop : u.drop pos.val = [] := by simp [hpos]
                have hcs1 : ulConfSymbols (g := g) ⟨.emit idx pos, inp₁, Z :: α⟩ =
                    [symbol.nonterminal B] ++ decodeULStack (Z :: α) := by
                  simp [ulConfSymbols, hcls, hdrop]
                rw [hcs1] at hder
                simpa [ulConfSymbols] using hder
              · exact False.elim ht
          | general s' => rw [hcls] at ht; exact False.elim ht
      | pop =>
          change (st₂, β) ∈ ulEps g .pop Z at ht
          rcases Z with _ | ⟨b | B⟩
          · simp only [ulEps, Set.mem_singleton_iff, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl⟩
            exact ⟨pref, hw, by simpa [ulConfSymbols, decodeULStack] using hder⟩
          · exact False.elim ht
          · simp only [ulEps, Set.mem_singleton_iff, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl⟩
            exact ⟨pref, hw, by simpa [ulConfSymbols, decodeULStack] using hder⟩
      | accept => exact False.elim ht

/-- Soundness: every word accepted by `pdaOfUltralinear g` (in any number of turns) belongs to
`grammar_language g`. -/
public theorem pdaOfUltralinear_sound [Fintype T] {g : grammar T} [Fintype g.nt]
    (hcf : grammar_context_free g) {w : List T}
    (hw : w ∈ (pdaOfUltralinear g).acceptsByFinalState) :
    w ∈ grammar_language g := by
  obtain ⟨qf, hqf, γ, hreach⟩ := hw
  have hqf_eq : qf = .accept := by
    simpa [pdaOfUltralinear] using hqf
  subst hqf_eq
  have hinv_init : ∃ pref : List T, w = pref ++ w ∧
      grammar_derives g [symbol.nonterminal g.initial]
        (pref.map symbol.terminal ++
          ulConfSymbols ⟨.active g.initial, w, [none]⟩) :=
    ⟨[], rfl, by simpa [ulConfSymbols, decodeULStack] using grammar_deri_self⟩
  have hinv_end : ∀ {c : conf (pdaOfUltralinear g)},
      (pdaOfUltralinear g).Reaches ⟨.active g.initial, w, [none]⟩ c →
      ∃ pref : List T, w = pref ++ c.input ∧
        grammar_derives g [symbol.nonterminal g.initial]
          (pref.map symbol.terminal ++ ulConfSymbols c) := by
    intro c hr
    induction hr with
    | refl => exact hinv_init
    | tail _ hstep ih => exact ulSound_step hcf ih hstep
  obtain ⟨pref, hw_eq, hder⟩ := hinv_end hreach
  simp only [List.append_nil] at hw_eq
  subst hw_eq
  simp only [ulConfSymbols, List.append_nil] at hder
  exact hder

/-! ## Completeness (`grammar_language g → (pdaOfUltralinear g).acceptsByFinalStateWithTurns`) -/

private lemma ulEmit_reaches_aux [Fintype T] {g : grammar T} [Fintype g.nt]
    (idx : Fin g.rules.length) {u : List T} {B : g.nt} {v : List T}
    (hcls : classifyOutput g.rules[idx.val].output_string = .linear1 u B v)
    (rem : List T) (Z : ULStack g) (α : List (ULStack g)) :
    ∀ (d pos : ℕ) (_hpos_bound : pos ≤ u.length) (hpos_lt : pos < maxRuleLen g + 1),
      u.length - pos = d →
      (pdaOfUltralinear g).ReachesWithTurns 0 true
        ⟨.emit idx ⟨pos, hpos_lt⟩, u.drop pos ++ rem, Z :: α⟩
        ⟨.active B, rem, Z :: α⟩ := by
  classical
  have hspec := classifyOutput_spec g.rules[idx.val].output_string
  rw [hcls] at hspec
  have hmax := output_length_le_maxRuleLen (List.getElem_mem idx.isLt)
  have hulen : u.length < maxRuleLen g + 1 := by
    have : u.length < g.rules[idx.val].output_string.length := by rw [hspec]; simp
    omega
  intro d
  induction d with
  | zero =>
      intro pos hpos_bound hpos_lt hd
      have heq : pos = u.length := by omega
      have hdrop : u.drop pos = [] := by simp [heq]
      rw [hdrop, List.nil_append]
      have hmem_eps : (.active B, [Z]) ∈ ulEps g (.emit idx ⟨pos, hpos_lt⟩) Z := by
        simp [ulEps, hcls, heq]
      have hstep : (pdaOfUltralinear g).Reaches₁
          ⟨.emit idx ⟨pos, hpos_lt⟩, rem, Z :: α⟩ ⟨.active B, rem, Z :: α⟩ := by
        rcases rem with _ | ⟨a, rem'⟩
        · exact ⟨.active B, [Z], hmem_eps, rfl⟩
        · exact Or.inr ⟨.active B, [Z], hmem_eps, rfl⟩
      exact .step_up (c₂ := ⟨.active B, rem, Z :: α⟩) (by simp) hstep .refl
  | succ d ih =>
      intro pos hpos_bound hpos_lt hd
      have hlt_u : pos < u.length := by omega
      have hdrop : u.drop pos = u[pos] :: u.drop (pos + 1) :=
        List.drop_eq_getElem_cons hlt_u
      rw [hdrop, List.cons_append]
      have hpos1_lt : pos + 1 < maxRuleLen g + 1 := by omega
      have hmem_tr : (.emit idx ⟨pos + 1, hpos1_lt⟩, [Z]) ∈
          ulTrans g (.emit idx ⟨pos, hpos_lt⟩) u[pos] Z := by
        simp [ulTrans, hcls, hlt_u, hpos1_lt]
      have hstep : (pdaOfUltralinear g).Reaches₁
          ⟨.emit idx ⟨pos, hpos_lt⟩, u[pos] :: (u.drop (pos + 1) ++ rem), Z :: α⟩
          ⟨.emit idx ⟨pos + 1, hpos1_lt⟩, u.drop (pos + 1) ++ rem, Z :: α⟩ :=
        Or.inl ⟨.emit idx ⟨pos + 1, hpos1_lt⟩, [Z], hmem_tr, rfl⟩
      have hrest := ih (pos + 1) (by omega) hpos1_lt (by omega)
      exact .step_up (c₂ := ⟨.emit idx ⟨pos + 1, hpos1_lt⟩, u.drop (pos + 1) ++ rem, Z :: α⟩)
        (by simp) hstep hrest

private lemma ulPop_terminals [Fintype T] {g : grammar T} [Fintype g.nt]
    (w : List T) (rem : List T) (stk : List (ULStack g)) :
    (pdaOfUltralinear g).ReachesWithTurns 0 false
      ⟨.pop, w ++ rem, w.map (fun t => (some (symbol.terminal t) : ULStack g)) ++ stk⟩
      ⟨.pop, rem, stk⟩ := by
  classical
  induction w with
  | nil => exact .refl
  | cons a w ih =>
      have hmem_tr : (.pop, ([] : List (ULStack g))) ∈
          ulTrans g .pop a (some (symbol.terminal a)) := by
        simp [ulTrans]
      have hstep : (pdaOfUltralinear g).Reaches₁
          ⟨.pop, (a :: w) ++ rem,
            (a :: w).map (fun t => (some (symbol.terminal t) : ULStack g)) ++ stk⟩
          ⟨.pop, w ++ rem,
            w.map (fun t => (some (symbol.terminal t) : ULStack g)) ++ stk⟩ :=
        Or.inl ⟨.pop, [], hmem_tr, rfl⟩
      exact .step_down
        (c₂ := ⟨.pop, w ++ rem, w.map (fun t => some (symbol.terminal t)) ++ stk⟩)
        (by simp) hstep ih

public lemma cf_derivesIn_sandwich_inv {g : CF_grammar T}
    {n : ℕ} {u v w : List T} {B : g.nt}
    (h : CF_derivesIn g n
      (u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal)
      (w.map symbol.terminal)) :
    ∃ m : List T, w = u ++ m ++ v ∧
      CF_derivesIn g n [symbol.nonterminal B] (m.map symbol.terminal) := by
  obtain ⟨zs₁₂, zs₃, n₁₂, n₃, hsum₁, hweq₁, hd₁₂, hd₃⟩ := cf_derivesIn_append_inv h
  obtain ⟨rfl, rfl⟩ := cf_derivesIn_terminals_eq hd₃
  obtain ⟨w₁₂, w₃, rfl, hzs₁₂_eq, hzs₃_eq⟩ := map_terminal_eq_append_inv hweq₁
  obtain ⟨zs₁, zs₂, n₁, n₂, hsum₂, hweq₂, hd₁, hd₂⟩ :=
    cf_derivesIn_append_inv (hzs₁₂_eq ▸ hd₁₂)
  obtain ⟨rfl, rfl⟩ := cf_derivesIn_terminals_eq hd₁
  obtain ⟨w₁, m, rfl, hzs₁_eq, hm_eq⟩ := map_terminal_eq_append_inv hweq₂
  have hinj : Function.Injective (symbol.terminal (T := T) (N := g.nt)) :=
    fun _ _ hab => by cases hab; rfl
  have hw₁ : w₁ = u := hinj.list_map hzs₁_eq.symm
  have hw₃ : w₃ = v := hinj.list_map hzs₃_eq.symm
  subst hw₁ hw₃
  have hn₂ : n₂ = n := by omega
  subst hn₂
  exact ⟨m, by simp [List.append_assoc], hm_eq ▸ hd₂⟩

private lemma ulPop_symbols_reaches [Fintype T] {g : grammar T} [Fintype g.nt]
    (hcf : grammar_context_free g) {k : ℕ} (rank : g.nt → Fin (k + 1)) (r₀ : ℕ)
    (ih_r : ∀ (B : g.nt), (rank B).val ≤ r₀ →
      ∀ {n : ℕ} {w : List T},
        CF_derivesIn (cfg_of_grammar g hcf) n [symbol.nonterminal B] (w.map symbol.terminal) →
        ∀ (rem : List T) (stk : List (ULStack g)), stk ≠ [] →
          (pdaOfUltralinear g).ReachesWithTurns (turnBound (maxRuleLen g) r₀) true
            ⟨.active B, w ++ rem, stk⟩ ⟨.pop, rem, stk⟩)
    (syms : List (symbol T g.nt))
    (hrank_syms : ∀ B, symbol.nonterminal B ∈ syms → (rank B).val ≤ r₀)
    {n : ℕ} {w : List T}
    (hder : CF_derivesIn (cfg_of_grammar g hcf) n syms (w.map symbol.terminal))
    (rem : List T) (stk : List (ULStack g)) (hstk : stk ≠ []) :
    (pdaOfUltralinear g).ReachesWithTurns
      (2 * syms.length * (halfBound (maxRuleLen g) r₀ + 1)) false
      ⟨.pop, w ++ rem, syms.map some ++ stk⟩ ⟨.pop, rem, stk⟩ := by
  classical
  induction syms generalizing n w rem with
  | nil =>
      obtain ⟨_, heq⟩ := cf_derivesIn_terminals_eq (u := []) hder
      have hinj : Function.Injective (symbol.terminal (T := T) (N := g.nt)) :=
        fun _ _ hab => by cases hab; rfl
      have hw : w = [] := hinj.list_map heq
      subst hw
      exact .refl
  | cons sym syms' ih =>
      have hder' : CF_derivesIn (cfg_of_grammar g hcf) n ([sym] ++ syms') (w.map symbol.terminal) :=
        hder
      obtain ⟨zs₁, zs₂, n₁, n₂, _, hweq, hd₁, hd₂⟩ := cf_derivesIn_append_inv hder'
      obtain ⟨w₁, w₂, rfl, hzs₁, hzs₂⟩ := map_terminal_eq_append_inv hweq
      have hrank_tail : ∀ B, symbol.nonterminal B ∈ syms' → (rank B).val ≤ r₀ :=
        fun B hB => hrank_syms B (List.mem_cons_of_mem _ hB)
      have htail := ih hrank_tail (hzs₂ ▸ hd₂) rem
      cases sym with
      | terminal a =>
          obtain ⟨_, heq_a⟩ := cf_derivesIn_terminals_eq (u := [a]) (hzs₁ ▸ hd₁)
          have hinj : Function.Injective (symbol.terminal (T := T) (N := g.nt)) :=
            fun _ _ hab => by cases hab; rfl
          have hw₁ : w₁ = [a] := hinj.list_map heq_a
          subst hw₁
          have hmem_tr : (.pop, ([] : List (ULStack g))) ∈
              ulTrans g .pop a (some (symbol.terminal a)) := by
            simp [ulTrans]
          have hstep : (pdaOfUltralinear g).Reaches₁
              ⟨.pop, ([a] ++ w₂) ++ rem,
                (symbol.terminal a :: syms').map some ++ stk⟩
              ⟨.pop, w₂ ++ rem, syms'.map some ++ stk⟩ :=
            Or.inl ⟨.pop, [], hmem_tr, rfl⟩
          have h1 : (pdaOfUltralinear g).ReachesWithTurns
              (2 * syms'.length * (halfBound (maxRuleLen g) r₀ + 1)) false
              ⟨.pop, ([a] ++ w₂) ++ rem,
                (symbol.terminal a :: syms').map some ++ stk⟩
              ⟨.pop, rem, stk⟩ :=
            .step_down (c₂ := ⟨.pop, w₂ ++ rem, syms'.map some ++ stk⟩)
              (by simp) hstep htail
          refine h1.mono ?_
          simp only [List.length_cons, Nat.mul_add, Nat.add_mul]
          omega
      | nonterminal B =>
          have hB_le : (rank B).val ≤ r₀ := hrank_syms B (List.mem_cons_self ..)
          have hstk_mid_ne : syms'.map some ++ stk ≠ [] := by simp [hstk]
          have hB_run := ih_r B hB_le (hzs₁ ▸ hd₁) (w₂ ++ rem)
            (syms'.map some ++ stk) hstk_mid_ne
          have hB_turn_inner : (pdaOfUltralinear g).ReachesWithTurns
              (turnBound (maxRuleLen g) r₀ + 1) false
              ⟨.active B, w₁ ++ (w₂ ++ rem), syms'.map some ++ stk⟩
              ⟨.pop, w₂ ++ rem, syms'.map some ++ stk⟩ :=
            .turn hB_run
          have hpop_B : (pdaOfUltralinear g).Reaches₁
              ⟨.pop, (w₁ ++ w₂) ++ rem,
                (symbol.nonterminal B :: syms').map some ++ stk⟩
              ⟨.active B, w₁ ++ (w₂ ++ rem), syms'.map some ++ stk⟩ := by
            rcases h_in : (w₁ ++ w₂) ++ rem with _ | ⟨x, xs⟩
            · have hw_nil : w₁ ++ (w₂ ++ rem) = [] := by
                simpa [List.append_assoc] using h_in
              rw [hw_nil]
              exact ⟨.active B, [], Set.mem_singleton _, rfl⟩
            · rw [show w₁ ++ (w₂ ++ rem) = x :: xs by simpa [List.append_assoc] using h_in]
              exact Or.inr ⟨.active B, [], Set.mem_singleton _, rfl⟩
          have hturn_B : (pdaOfUltralinear g).ReachesWithTurns
              (turnBound (maxRuleLen g) r₀ + 1) false
              ⟨.pop, (w₁ ++ w₂) ++ rem,
                (symbol.nonterminal B :: syms').map some ++ stk⟩
              ⟨.pop, w₂ ++ rem, syms'.map some ++ stk⟩ :=
            .step_down (by simp) hpop_B hB_turn_inner
          have hk_head : turnBound (maxRuleLen g) r₀ + 1 =
              2 * (halfBound (maxRuleLen g) r₀ + 1) := by
            unfold turnBound; omega
          rw [hk_head] at hturn_B
          have hph_even : phaseAfter false (2 * (halfBound (maxRuleLen g) r₀ + 1)) = false :=
            phaseAfter_even false (by omega)
          have hcomb := hturn_B.trans (hph_even.symm ▸ htail)
          have hlen_eq : 2 * (halfBound (maxRuleLen g) r₀ + 1) +
              2 * syms'.length * (halfBound (maxRuleLen g) r₀ + 1) =
              2 * (symbol.nonterminal B :: syms').length *
                (halfBound (maxRuleLen g) r₀ + 1) := by
            simp only [List.length_cons, Nat.mul_add, Nat.add_mul]
            omega
          rwa [hlen_eq] at hcomb

private lemma cf_transforms_singleton_nt_inv {g : grammar T} (hcf : grammar_context_free g)
    {A : g.nt} {mid : List (symbol T g.nt)}
    (htr : CF_transforms (cfg_of_grammar g hcf) [symbol.nonterminal A] mid) :
    ∃ idx : Fin g.rules.length,
      g.rules[idx.val].input_N = A ∧ mid = g.rules[idx.val].output_string := by
  unfold CF_transforms cfg_of_grammar at htr
  dsimp only at htr
  rcases htr with ⟨r, c, d, hr, hbef, rfl⟩
  have hcd : c = [] ∧ r.1 = A ∧ d = [] := by
    have h1 : ([symbol.nonterminal A] : List (symbol T g.nt)) =
        List.map symbol.terminal ([] : List T) ++ [symbol.nonterminal A] ++
          List.map symbol.terminal ([] : List T) := by simp
    rw [h1] at hbef
    obtain ⟨hc, hrA, hd⟩ := eq_of_terminal_sandwich (g := g) hbef
    exact ⟨by simpa using hc, hrA, by simpa using hd⟩
  rcases hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨gr, hgr_mem, hgr_eq⟩ := List.mem_map.mp hr
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hgr_mem
  have hget : g.rules[idx.val] = gr := hidx
  refine ⟨idx, ?_, ?_⟩
  · rw [hget]
    exact congrArg Prod.fst hgr_eq
  · simpa [cfrule_of_grule, hget] using (congrArg Prod.snd hgr_eq).symm

private lemma cf_derivesIn_head_step {cfg : CF_grammar T} {n : ℕ}
    {w₁ w₃ : List (symbol T cfg.nt)}
    (h : CF_derivesIn cfg (n + 1) w₁ w₃) :
    ∃ w₂, CF_transforms cfg w₁ w₂ ∧ CF_derivesIn cfg n w₂ w₃ := by
  induction n generalizing w₃ with
  | zero =>
      cases h with
      | tail h0 htr =>
          cases h0
          exact ⟨w₃, htr, .refl _⟩
  | succ n ih =>
      cases h with
      | tail hprev htr =>
          obtain ⟨w₂, hfirst, hmid⟩ := ih hprev
          exact ⟨w₂, hfirst, hmid.tail htr⟩

private lemma cf_derivesIn_zero_eq' {cfg : CF_grammar T} {a b : List (symbol T cfg.nt)}
    (h : CF_derivesIn cfg 0 a b) : a = b := by
  cases h
  rfl

/-- Main completeness lemma by nested strong induction on rank bound `r` and derivation step
count `n`. -/
public theorem ulActive_reaches_of_derivesIn [Fintype T] {g : grammar T} [Fintype g.nt]
    (hcf : grammar_context_free g) {k : ℕ} (rank : g.nt → Fin (k + 1))
    (hrules : ∀ r ∈ g.rules,
      (linear_output r.output_string ∧
        ∀ B, symbol.nonterminal B ∈ r.output_string → rank B ≤ rank r.input_N) ∨
      (∀ B, symbol.nonterminal B ∈ r.output_string → rank B < rank r.input_N))
    (r : ℕ) :
    ∀ (A : g.nt), (rank A).val ≤ r →
      ∀ {n : ℕ} {w : List T},
        CF_derivesIn (cfg_of_grammar g hcf) n [symbol.nonterminal A] (w.map symbol.terminal) →
        ∀ (rem : List T) (stk : List (ULStack g)), stk ≠ [] →
          (pdaOfUltralinear g).ReachesWithTurns (turnBound (maxRuleLen g) r) true
            ⟨.active A, w ++ rem, stk⟩ ⟨.pop, rem, stk⟩ := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih_r =>
      intro A hA n
      induction n using Nat.strong_induction_on generalizing A with
      | h n ih_n =>
          intro w hder rem stk hstk
          rcases stk with _ | ⟨Z, α⟩
          · exact absurd rfl hstk
          rcases n with _ | n'
          · exfalso
            have heq : ([symbol.nonterminal A] : List (symbol T g.nt)) = w.map symbol.terminal :=
              cf_derivesIn_zero_eq' hder
            have hmem : symbol.nonterminal A ∈ ([symbol.nonterminal A] : List (symbol T g.nt)) :=
              List.mem_singleton_self _
            rw [heq] at hmem
            simp [List.mem_map] at hmem
          · obtain ⟨mid, hfirst, hrest_der⟩ := cf_derivesIn_head_step hder
            obtain ⟨idx, hA_eq, rfl⟩ := cf_transforms_singleton_nt_inv hcf hfirst
            have hgr_mem : g.rules[idx.val] ∈ g.rules := List.getElem_mem idx.isLt
            have hactive_step : (pdaOfUltralinear g).Reaches₁
                ⟨.active A, w ++ rem, Z :: α⟩
                ⟨(activeRuleStep g idx Z).1, w ++ rem, (activeRuleStep g idx Z).2 ++ α⟩ := by
              rcases h_in : w ++ rem with _ | ⟨x, xs⟩
              · exact ⟨(activeRuleStep g idx Z).1, (activeRuleStep g idx Z).2,
                  ⟨idx, hA_eq, rfl⟩, rfl⟩
              · exact Or.inr ⟨(activeRuleStep g idx Z).1, (activeRuleStep g idx Z).2,
                  ⟨idx, hA_eq, rfl⟩, rfl⟩
            have hspec := classifyOutput_spec g.rules[idx.val].output_string
            unfold activeRuleStep at hactive_step
            cases hcls : classifyOutput g.rules[idx.val].output_string with
            | termOnly w₀ =>
                rw [hcls] at hspec hactive_step
                obtain ⟨_, heq_w⟩ := cf_derivesIn_terminals_eq (u := w₀) (hspec ▸ hrest_der)
                have hinj : Function.Injective (symbol.terminal (T := T) (N := g.nt)) :=
                  fun _ _ hab => by cases hab; rfl
                have hw : w = w₀ := hinj.list_map heq_w
                subst w
                have hturn_w₀ : (pdaOfUltralinear g).ReachesWithTurns 1 true
                    ⟨.pop, w₀ ++ rem,
                      w₀.map (fun t => some (symbol.terminal t)) ++ Z :: α⟩
                    ⟨.pop, rem, Z :: α⟩ :=
                  .turn (ulPop_terminals w₀ rem (Z :: α))
                have hstep_w₀ : (pdaOfUltralinear g).Reaches₁
                    ⟨.active A, w₀ ++ rem, Z :: α⟩
                    ⟨.pop, w₀ ++ rem,
                      w₀.map (fun t => some (symbol.terminal t)) ++ Z :: α⟩ := by
                  simpa [List.append_assoc] using hactive_step
                have h1 : (pdaOfUltralinear g).ReachesWithTurns 1 true
                    ⟨.active A, w₀ ++ rem, Z :: α⟩ ⟨.pop, rem, Z :: α⟩ :=
                  .step_up (by simp) hstep_w₀ hturn_w₀
                exact h1.mono (by simp only [turnBound]; omega)
            | linear1 u B v =>
                rw [hcls] at hspec hactive_step
                obtain ⟨m, hw_eq, hm_der⟩ := cf_derivesIn_sandwich_inv (hspec ▸ hrest_der)
                subst hw_eq
                have hB_mem : symbol.nonterminal B ∈ g.rules[idx.val].output_string := by
                  rw [hspec]; simp
                have hB_le : (rank B).val ≤ r := by
                  rcases hrules g.rules[idx.val] hgr_mem with ⟨_, hle⟩ | hlt
                  · exact le_trans (hle B hB_mem) (hA_eq ▸ hA)
                  · exact le_trans (Nat.le_of_lt (hlt B hB_mem)) (hA_eq ▸ hA)
                let stk_v := v.map (fun t => (some (symbol.terminal t) : ULStack g)) ++ Z :: α
                rcases hstk_v : stk_v with _ | ⟨Zv, αv⟩
                · simp [stk_v] at hstk_v
                have hemit := ulEmit_reaches_aux idx hcls (m ++ v ++ rem) Zv αv
                  u.length 0 (Nat.zero_le _) (Nat.zero_lt_succ _) (Nat.sub_zero _)
                rw [List.drop_zero, ← hstk_v] at hemit
                have hB_run := ih_n n' (Nat.lt_succ_self n') B hB_le hm_der
                  (v ++ rem) stk_v (by simp [stk_v])
                have hpop_v : (pdaOfUltralinear g).ReachesWithTurns 0 false
                    ⟨.pop, v ++ rem, stk_v⟩ ⟨.pop, rem, Z :: α⟩ :=
                  ulPop_terminals v rem (Z :: α)
                have hstep_lin : (pdaOfUltralinear g).Reaches₁
                    ⟨.active A, (u ++ m ++ v) ++ rem, Z :: α⟩
                    ⟨.emit idx ⟨0, Nat.zero_lt_succ _⟩, u ++ (m ++ v ++ rem), stk_v⟩ := by
                  simpa [stk_v, List.append_assoc] using hactive_step
                have hup_part : (pdaOfUltralinear g).ReachesWithTurns 0 true
                    ⟨.active A, (u ++ m ++ v) ++ rem, Z :: α⟩
                    ⟨.active B, m ++ (v ++ rem), stk_v⟩ :=
                  .step_up (c₂ := ⟨.emit idx ⟨0, Nat.zero_lt_succ _⟩,
                    u ++ (m ++ v ++ rem), stk_v⟩)
                    (by simp [stk_v]) hstep_lin (by simpa [List.append_assoc] using hemit)
                have hph := phaseAfter_turnBound (maxRuleLen g) r
                have hmid_down : (pdaOfUltralinear g).ReachesWithTurns
                    (turnBound (maxRuleLen g) r + 0) true
                    ⟨.active B, m ++ (v ++ rem), stk_v⟩ ⟨.pop, rem, Z :: α⟩ :=
                  hB_run.trans (hph.symm ▸ hpop_v)
                exact hup_part.trans_zero (by simpa using hmid_down)
            | general s' =>
                rw [hcls] at hspec hactive_step
                obtain ⟨rfl, hnot_lin⟩ := hspec
                have hlt_all : ∀ B, symbol.nonterminal B ∈ g.rules[idx.val].output_string →
                    rank B < rank g.rules[idx.val].input_N := by
                  rcases hrules g.rules[idx.val] hgr_mem with ⟨hlin, _⟩ | hlt
                  · exact absurd hlin hnot_lin
                  · exact hlt
                rcases r with _ | r₀
                · exfalso
                  apply hnot_lin
                  left
                  intro sym hsym
                  cases sym with
                  | terminal t => exact ⟨t, rfl⟩
                  | nonterminal B =>
                      have hltB : (rank B).val < (rank A).val := hA_eq ▸ hlt_all B hsym
                      omega
                · have hrank_le_r₀ : ∀ B,
                      symbol.nonterminal B ∈ g.rules[idx.val].output_string →
                      (rank B).val ≤ r₀ := by
                    intro B hB
                    have hltB : (rank B).val < (rank A).val := hA_eq ▸ hlt_all B hB
                    omega
                  have hpop_syms := ulPop_symbols_reaches hcf rank r₀
                    (ih_r r₀ (Nat.lt_succ_self r₀))
                    g.rules[idx.val].output_string hrank_le_r₀ hrest_der rem (Z :: α) (by simp)
                  have hturn_syms : (pdaOfUltralinear g).ReachesWithTurns
                      (2 * g.rules[idx.val].output_string.length *
                        (halfBound (maxRuleLen g) r₀ + 1) + 1) true
                      ⟨.pop, w ++ rem,
                        g.rules[idx.val].output_string.map some ++ Z :: α⟩
                      ⟨.pop, rem, Z :: α⟩ :=
                    .turn hpop_syms
                  have hstep_gen : (pdaOfUltralinear g).Reaches₁
                      ⟨.active A, w ++ rem, Z :: α⟩
                      ⟨.pop, w ++ rem,
                        g.rules[idx.val].output_string.map some ++ Z :: α⟩ := by
                    simpa [List.append_assoc] using hactive_step
                  have h1 : (pdaOfUltralinear g).ReachesWithTurns
                      (2 * g.rules[idx.val].output_string.length *
                        (halfBound (maxRuleLen g) r₀ + 1) + 1) true
                      ⟨.active A, w ++ rem, Z :: α⟩ ⟨.pop, rem, Z :: α⟩ :=
                    .step_up (by simp) hstep_gen hturn_syms
                  have hout_le : g.rules[idx.val].output_string.length ≤ maxRuleLen g :=
                    output_length_le_maxRuleLen hgr_mem
                  refine h1.mono ?_
                  simp only [turnBound, halfBound]
                  have hmul : g.rules[idx.val].output_string.length *
                        (halfBound (maxRuleLen g) r₀ + 1) ≤
                      maxRuleLen g * (halfBound (maxRuleLen g) r₀ + 1) :=
                    Nat.mul_le_mul_right _ hout_le
                  have hmul2 : 2 * g.rules[idx.val].output_string.length *
                        (halfBound (maxRuleLen g) r₀ + 1) =
                      2 * (g.rules[idx.val].output_string.length *
                        (halfBound (maxRuleLen g) r₀ + 1)) := Nat.mul_assoc _ _ _
                  omega

/-- For any rank-`k` ultralinear grammar `g` with `[Fintype g.nt] [Fintype T]`,
`pdaOfUltralinear g` accepts in `turnBound (maxRuleLen g) k` turns precisely
`grammar_language g`. -/
public theorem pdaOfUltralinear_acceptsByFinalStateWithTurns [Fintype T]
    {g : grammar T} [Fintype g.nt] {k : ℕ} (hg : grammar_ultralinear_rank k g) :
    (pdaOfUltralinear g).acceptsByFinalStateWithTurns (turnBound (maxRuleLen g) k) =
      grammar_language g := by
  classical
  obtain ⟨hcf, rank, hrules⟩ := hg
  ext w
  constructor
  · rintro ⟨qf, hqf, γ, hreach⟩
    exact pdaOfUltralinear_sound hcf ⟨qf, hqf, γ, hreach.toReaches⟩
  · intro hw
    have hcf_der : CF_derives (cfg_of_grammar g hcf)
        [symbol.nonterminal g.initial] (w.map symbol.terminal) :=
      (cfg_of_grammar_derives_iff g hcf _ _).mpr hw
    obtain ⟨n, hderIn⟩ := CF_derivesIn_of_derives hcf_der
    have hinit_le : (rank g.initial).val ≤ k := Nat.le_of_lt_succ (rank g.initial).isLt
    have hrun := ulActive_reaches_of_derivesIn hcf rank hrules k
      g.initial hinit_le hderIn [] [none] (by simp)
    have hacc_step : (pdaOfUltralinear g).Reaches₁
        ⟨.pop, [], [none]⟩ ⟨.accept, [], [none]⟩ :=
      ⟨.accept, [none], Set.mem_singleton _, rfl⟩
    have hacc_down : (pdaOfUltralinear g).ReachesWithTurns 0 false
        ⟨.pop, [], [none]⟩ ⟨.accept, [], [none]⟩ :=
      .step_down (c₂ := ⟨.accept, [], [none]⟩) (by simp) hacc_step .refl
    have hph := phaseAfter_turnBound (maxRuleLen g) k
    have htot := hrun.trans (hph.symm ▸ hacc_down)
    rw [Nat.add_zero, List.append_nil] at htot
    exact ⟨.accept, Set.mem_singleton _, [none], htot⟩

/-- Every rank-`k` ultralinear language over a finite alphabet is recognized by a
finite-turn PDA (specifically in `turnBound D k` turns). -/
public theorem is_FiniteTurnPDA_of_is_Ultralinear_rank [Fintype T] {k : ℕ} {L : Language T}
    (hg : ∃ g : grammar T, grammar_ultralinear_rank k g ∧ grammar_language g = L) :
    ∃ K : ℕ, is_kTurnPDA K L := by
  obtain ⟨g, hgk, rfl⟩ := hg
  let g' := restrictGrammar g
  have hg' : grammar_ultralinear_rank k g' := restrictGrammar_ultralinear_rank hgk
  refine ⟨turnBound (maxRuleLen g') k, ULState g', ULStack g',
    inferInstance, inferInstance, pdaOfUltralinear g', ?_⟩
  rw [pdaOfUltralinear_acceptsByFinalStateWithTurns hg',
      ← grammar_language_eq_restrictGrammar g]

/-- Every linear language over a finite alphabet is recognized by a **`1`-turn PDA**. -/
public theorem is_kTurnPDA_one_of_is_Linear [Fintype T] {L : Language T}
    (hL : is_Linear L) : is_kTurnPDA 1 L := by
  obtain ⟨g, hlin, rfl⟩ := hL
  let g' := restrictGrammar g
  have hg' : grammar_ultralinear_rank 0 g' :=
    restrictGrammar_ultralinear_rank (grammar_ultralinear_rank_zero_iff.mpr hlin)
  refine ⟨ULState g', ULStack g', inferInstance, inferInstance, pdaOfUltralinear g', ?_⟩
  have h := pdaOfUltralinear_acceptsByFinalStateWithTurns hg'
  rw [turnBound_zero] at h
  rw [h, ← grammar_language_eq_restrictGrammar g]

end GrammarToPDA

end
