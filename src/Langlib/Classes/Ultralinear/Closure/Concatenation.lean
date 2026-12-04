module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
public import Langlib.Classes.RecursivelyEnumerable.Basics.Lifting
public import Langlib.Automata.FiniteTurn.Equivalence.GrammarToPDA
public import Langlib.Utilities.ClosurePredicates
@[expose]
public section

/-! # Ultralinear Languages Are Closed Under Concatenation

Unlike linear languages, ultralinear languages **are** closed under concatenation!
Given `g₁` of ultralinear rank `k₁` and `g₂` of ultralinear rank `k₂`, `concat_grammar g₁ g₂`
adds a fresh start symbol `none` of rank `max k₁ k₂ + 1` with the single Clause-2 rule
`none → [S₁, S₂]`, where `S₁` and `S₂` have strictly smaller rank `≤ max k₁ k₂`.
-/

variable {T : Type}

/-- Direct context-free concatenation grammar for two grammars `g₁` and `g₂`. -/
@[reducible]
public def concat_grammar (g₁ g₂ : grammar T) : grammar T :=
  grammar.mk (Option (g₁.nt ⊕ g₂.nt)) none
    (⟨[], none, [],
      [symbol.nonterminal (some (Sum.inl g₁.initial)),
       symbol.nonterminal (some (Sum.inr g₂.initial))]⟩ ::
      (List.map (lift_rule_ (some ∘ Sum.inl)) g₁.rules ++
       List.map (lift_rule_ (some ∘ Sum.inr)) g₂.rules))

section ConcatLifting

variable {g₁ g₂ : grammar T}

private def concatSink₁ : (concat_grammar g₁ g₂).nt → Option g₁.nt
  | none => none
  | some (Sum.inl n) => some n
  | some (Sum.inr _) => none

private def concatSink₂ : (concat_grammar g₁ g₂).nt → Option g₂.nt
  | none => none
  | some (Sum.inl _) => none
  | some (Sum.inr n) => some n

private def concatLG₁ : lifted_grammar_ T :=
  lifted_grammar_.mk g₁ (concat_grammar g₁ g₂) (Option.some ∘ Sum.inl) concatSink₁
    (fun _ _ h => Sum.inl_injective (Option.some_injective _ h))
    (by
      intro x y hyp
      match x with
      | none => right; rfl
      | some (Sum.inl _) =>
          match y with
          | none => rw [hyp]; right; rfl
          | some (Sum.inl _) =>
              left
              simp only [concatSink₁] at hyp
              exact congrArg (fun nt => some (Sum.inl nt)) (Option.some.inj hyp)
          | some (Sum.inr _) => cases hyp
      | some (Sum.inr _) => right; rfl)
    (fun _ => rfl)
    (fun r hyp => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨r, hyp, rfl⟩)))
    (by
      rintro r ⟨rin, n₀, rnt⟩
      rcases List.mem_cons.1 rin with rfl | rin
      · cases rnt
      rcases List.mem_append.1 rin with rin | rin
      · exact let ⟨r₁, r₁_in, r₁_lift⟩ := List.mem_map.1 rin; ⟨r₁, r₁_in, r₁_lift⟩
      · exfalso
        rcases List.mem_map.1 rin with ⟨_, _, rfl⟩
        simp [lift_rule_] at rnt)

private def concatLG₂ : lifted_grammar_ T :=
  lifted_grammar_.mk g₂ (concat_grammar g₁ g₂) (Option.some ∘ Sum.inr) concatSink₂
    (fun _ _ h => Sum.inr_injective (Option.some_injective _ h))
    (by
      intro x y hyp
      match x with
      | none => right; rfl
      | some (Sum.inl _) => right; rfl
      | some (Sum.inr _) =>
          match y with
          | none => right; rw [hyp]; rfl
          | some (Sum.inl _) => cases hyp
          | some (Sum.inr _) =>
              left
              simp only [concatSink₂] at hyp
              exact congrArg (fun nt => some (Sum.inr nt)) (Option.some.inj hyp))
    (fun _ => rfl)
    (fun r hyp => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hyp, rfl⟩)))
    (by
      rintro r ⟨rin, n₀, rnt⟩
      rcases List.mem_cons.1 rin with rfl | rin
      · cases rnt
      rcases List.mem_append.1 rin with rin | rin
      · exfalso
        rcases List.mem_map.1 rin with ⟨_, _, rfl⟩
        simp [lift_rule_] at rnt
      · exact let ⟨r₂, r₂_in, r₂_lift⟩ := List.mem_map.1 rin; ⟨r₂, r₂_in, r₂_lift⟩)

private lemma linear_output_lift_concat {N₁ N₂ : Type} (f : N₁ → N₂)
    {s : List (symbol T N₁)} (hs : linear_output s) :
    linear_output (lift_string_ f s) := by
  rcases hs with hs | ⟨u, B, v, rfl⟩
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, rfl⟩ := hs y hy
    exact ⟨t, rfl⟩
  · right
    refine ⟨u, f B, v, ?_⟩
    simp only [lift_string_, List.map_append, List.map_cons, List.map_nil,
      List.map_map, lift_symbol_]
    rw [show (lift_symbol_ f ∘ (symbol.terminal : T → symbol T N₁)) =
      (symbol.terminal : T → symbol T N₂) by funext t; rfl]

private lemma mem_nonterminal_lift_concat {N₁ N₂ : Type} {f : N₁ → N₂}
    {s : List (symbol T N₁)} {Y : N₂}
    (hY : symbol.nonterminal Y ∈ lift_string_ f s) :
    ∃ B : N₁, Y = f B ∧ symbol.nonterminal B ∈ s := by
  unfold lift_string_ at hY
  obtain ⟨sym, hsym, heq⟩ := List.mem_map.mp hY
  cases sym with
  | terminal t => simp [lift_symbol_] at heq
  | nonterminal B =>
      simp only [lift_symbol_, symbol.nonterminal.injEq] at heq
      exact ⟨B, heq.symm, hsym⟩

/-- `concat_grammar g₁ g₂` is context-free whenever `g₁` and `g₂` are context-free. -/
public theorem concat_grammar_cf {g₁ g₂ : grammar T}
    (hcf₁ : grammar_context_free g₁) (hcf₂ : grammar_context_free g₂) :
    grammar_context_free (concat_grammar g₁ g₂) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨rfl, rfl⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hL, hR⟩ := hcf₁ r₁ hr₁
    exact ⟨by change lift_string_ _ r₁.input_L = []; rw [hL]; rfl,
           by change lift_string_ _ r₁.input_R = []; rw [hR]; rfl⟩
  · obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hL, hR⟩ := hcf₂ r₂ hr₂
    exact ⟨by change lift_string_ _ r₂.input_L = []; rw [hL]; rfl,
           by change lift_string_ _ r₂.input_R = []; rw [hR]; rfl⟩

/-- `concat_grammar g₁ g₂` has ultralinear rank `max k₁ k₂ + 1`. -/
public theorem concat_grammar_ultralinear_rank {k₁ k₂ : ℕ} {g₁ g₂ : grammar T}
    (h₁ : grammar_ultralinear_rank k₁ g₁) (h₂ : grammar_ultralinear_rank k₂ g₂) :
    grammar_ultralinear_rank (max k₁ k₂ + 1) (concat_grammar g₁ g₂) := by
  obtain ⟨hcf₁, rank₁, hr₁⟩ := h₁
  obtain ⟨hcf₂, rank₂, hr₂⟩ := h₂
  let rankC : (concat_grammar g₁ g₂).nt → Fin (max k₁ k₂ + 1 + 1)
    | none => ⟨max k₁ k₂ + 1, Nat.lt_succ_self _⟩
    | some (Sum.inl A) => ⟨(rank₁ A).val, by have := (rank₁ A).isLt; omega⟩
    | some (Sum.inr B) => ⟨(rank₂ B).val, by have := (rank₂ B).isLt; omega⟩
  refine ⟨concat_grammar_cf hcf₁ hcf₂, rankC, ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · right
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with hX | hX
    · injection hX with hX_eq; subst hX_eq
      show (rank₁ g₁.initial).val < max k₁ k₂ + 1
      have := (rank₁ g₁.initial).isLt; omega
    · injection hX with hX_eq; subst hX_eq
      show (rank₂ g₂.initial).val < max k₁ k₂ + 1
      have := (rank₂ g₂.initial).isLt; omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₁, hr₁_mem, rfl⟩ := List.mem_map.mp hr
    rcases hr₁ r₁ hr₁_mem with ⟨hlin, hle⟩ | hlt
    · left
      refine ⟨linear_output_lift_concat _ hlin, ?_⟩
      intro X hX
      obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_concat hX
      exact hle B hB
    · right
      intro X hX
      obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_concat hX
      exact hlt B hB
  · obtain ⟨r₂, hr₂_mem, rfl⟩ := List.mem_map.mp hr
    rcases hr₂ r₂ hr₂_mem with ⟨hlin, hle⟩ | hlt
    · left
      refine ⟨linear_output_lift_concat _ hlin, ?_⟩
      intro X hX
      obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_concat hX
      exact hle B hB
    · right
      intro X hX
      obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_concat hX
      exact hlt B hB

private lemma cf_derivesIn_zero_eq_concat {cfg : CF_grammar T} {u v : List (symbol T cfg.nt)}
    (h : CF_derivesIn cfg 0 u v) : u = v := by
  cases h; rfl

private lemma cf_derivesIn_succ_head_concat {cfg : CF_grammar T} :
    ∀ {n : ℕ} {u v : List (symbol T cfg.nt)},
      CF_derivesIn cfg (n + 1) u v →
      ∃ mid, CF_transforms cfg u mid ∧ CF_derivesIn cfg n mid v
  | 0, _, _, .tail h0 htr => by
      rw [cf_derivesIn_zero_eq_concat h0]
      exact ⟨_, htr, .refl _⟩
  | _ + 1, _, _, .tail hprev htr => by
      obtain ⟨mid, hf, hm⟩ := cf_derivesIn_succ_head_concat hprev
      exact ⟨mid, hf, hm.tail htr⟩

private lemma cf_derives_of_derivesIn {cfg : CF_grammar T} :
    ∀ {n : ℕ} {u v : List (symbol T cfg.nt)},
      CF_derivesIn cfg n u v → CF_derives cfg u v
  | 0, _, _, h0 => by rw [cf_derivesIn_zero_eq_concat h0]; exact Relation.ReflTransGen.refl
  | _ + 1, _, _, .tail hprev htr => (cf_derives_of_derivesIn hprev).tail htr

/-- For context-free `g₁` and `g₂`, `concat_grammar g₁ g₂` generates `L(g₁) * L(g₂)`. -/
public theorem grammar_language_concat_grammar {g₁ g₂ : grammar T}
    (hcf₁ : grammar_context_free g₁) (hcf₂ : grammar_context_free g₂) :
    grammar_language (concat_grammar g₁ g₂) =
      grammar_language g₁ * grammar_language g₂ := by
  have hcf := concat_grammar_cf hcf₁ hcf₂
  ext w
  rw [Language.mem_mul]
  constructor
  · intro hw
    have hcf_der : CF_derives (cfg_of_grammar (concat_grammar g₁ g₂) hcf)
        [symbol.nonterminal none] (w.map symbol.terminal) :=
      (cfg_of_grammar_derives_iff (concat_grammar g₁ g₂) hcf _ _).mpr hw
    obtain ⟨n, hderIn⟩ := CF_derivesIn_of_derives hcf_der
    rcases n with _ | n'
    · exfalso
      have heq := cf_derivesIn_zero_eq_concat hderIn
      cases w <;> simp at heq
    · obtain ⟨mid, hfirst, hrest⟩ := cf_derivesIn_succ_head_concat hderIn
      unfold CF_transforms cfg_of_grammar at hfirst
      dsimp only at hfirst
      rcases hfirst with ⟨r_cf, c, d, hr_cf, hbef, rfl⟩
      have hcd : c = [] ∧ r_cf.1 = (none : Option (g₁.nt ⊕ g₂.nt)) ∧ d = [] := by
        have h1 : ([symbol.nonterminal (none : Option (g₁.nt ⊕ g₂.nt))] :
            List (symbol T (Option (g₁.nt ⊕ g₂.nt)))) =
            List.map symbol.terminal ([] : List T) ++ [symbol.nonterminal none] ++
              List.map symbol.terminal ([] : List T) := by simp
        rw [h1] at hbef
        obtain ⟨hc, hrX, hd⟩ := eq_of_terminal_sandwich (g := concat_grammar g₁ g₂) hbef
        exact ⟨by simpa using hc, hrX, by simpa using hd⟩
      rcases hcd with ⟨rfl, hr_none, rfl⟩
      simp only [List.nil_append, List.append_nil] at hrest
      obtain ⟨gr, hgr_mem, hgr_eq⟩ := List.mem_map.mp hr_cf
      have hgr_in : gr.input_N = none := (congrArg Prod.fst hgr_eq).trans hr_none
      have hout_eq : gr.output_string = r_cf.2 := congrArg Prod.snd hgr_eq
      rw [← hout_eq] at hrest
      rcases List.mem_cons.mp hgr_mem with rfl | hgr_rest
      · have hrest' : CF_derivesIn (cfg_of_grammar (concat_grammar g₁ g₂) hcf) n'
            ([symbol.nonterminal (some (Sum.inl g₁.initial))] ++
             [symbol.nonterminal (some (Sum.inr g₂.initial))])
            (w.map symbol.terminal) := hrest
        obtain ⟨zs₁, zs₂, n₁, n₂, _, hweq, hd₁, hd₂⟩ := cf_derivesIn_append_inv hrest'
        obtain ⟨u, v, rfl, hzs₁, hzs₂⟩ := map_terminal_eq_append_inv hweq
        have hgd₁ : grammar_derives (concat_grammar g₁ g₂)
            [symbol.nonterminal (some (Sum.inl g₁.initial))] (u.map symbol.terminal) :=
          (cfg_of_grammar_derives_iff (concat_grammar g₁ g₂) hcf _ _).mp
            (cf_derives_of_derivesIn (hzs₁ ▸ hd₁))
        have hgd₂ : grammar_derives (concat_grammar g₁ g₂)
            [symbol.nonterminal (some (Sum.inr g₂.initial))] (v.map symbol.terminal) :=
          (cfg_of_grammar_derives_iff (concat_grammar g₁ g₂) hcf _ _).mp
            (cf_derives_of_derivesIn (hzs₂ ▸ hd₂))
        have hu : u ∈ grammar_language g₁ := by
          have hs₁ := sink_deri_ (concatLG₁ (g₁ := g₁) (g₂ := g₂)) hgd₁ (by
            intro a ha
            rcases List.mem_singleton.mp ha with rfl
            exact ⟨g₁.initial, rfl⟩)
          dsimp only [concatLG₁] at hs₁
          rw [sink_string_map_terminal_] at hs₁
          exact hs₁
        have hv : v ∈ grammar_language g₂ := by
          have hs₂ := sink_deri_ (concatLG₂ (g₁ := g₁) (g₂ := g₂)) hgd₂ (by
            intro a ha
            rcases List.mem_singleton.mp ha with rfl
            exact ⟨g₂.initial, rfl⟩)
          dsimp only [concatLG₂] at hs₂
          rw [sink_string_map_terminal_] at hs₂
          exact hs₂
        exact ⟨u, hu, v, hv, rfl⟩
      · exfalso
        rcases List.mem_append.mp hgr_rest with h1 | h2
        · obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp h1
          simp [lift_rule_] at hgr_in
        · obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp h2
          simp [lift_rule_] at hgr_in
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hl₁ := lift_deri_ (concatLG₁ (g₁ := g₁) (g₂ := g₂)) hu
    dsimp only [concatLG₁] at hl₁
    rw [lift_string_map_terminal_] at hl₁
    have hl₂ := lift_deri_ (concatLG₂ (g₁ := g₁) (g₂ := g₂)) hv
    dsimp only [concatLG₂] at hl₂
    rw [lift_string_map_terminal_] at hl₂
    have hstart : grammar_derives (concat_grammar g₁ g₂) [symbol.nonterminal none]
        ([symbol.nonterminal (some (Sum.inl g₁.initial))] ++
         [symbol.nonterminal (some (Sum.inr g₂.initial))]) :=
      grammar_deri_of_tran ⟨_, List.mem_cons_self .., [], [], by simp, by simp⟩
    have hpair : grammar_derives (concat_grammar g₁ g₂)
        ([symbol.nonterminal (some (Sum.inl g₁.initial))] ++
         [symbol.nonterminal (some (Sum.inr g₂.initial))])
        (u.map symbol.terminal ++ v.map symbol.terminal) :=
      (grammar_deri_with_postfix _ hl₁).trans (grammar_deri_with_prefix _ hl₂)
    change grammar_derives (concat_grammar g₁ g₂) [symbol.nonterminal none]
      ((u ++ v).map symbol.terminal)
    rw [List.map_append]
    exact grammar_deri_of_deri_deri hstart hpair

end ConcatLifting

/-- Concatenating rank-`k₁` and rank-`k₂` ultralinear languages yields rank `max k₁ k₂ + 1`. -/
public theorem is_Ultralinear_rank_mul {k₁ k₂ : ℕ} {L₁ L₂ : Language T}
    (h₁ : is_Ultralinear_rank k₁ L₁) (h₂ : is_Ultralinear_rank k₂ L₂) :
    is_Ultralinear_rank (max k₁ k₂ + 1) (L₁ * L₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, rfl⟩ := h₂
  exact ⟨concat_grammar g₁ g₂, concat_grammar_ultralinear_rank hg₁ hg₂,
    grammar_language_concat_grammar hg₁.1 hg₂.1⟩

/-- Ultralinear languages are closed under concatenation. -/
public theorem is_Ultralinear_mul {L₁ L₂ : Language T}
    (h₁ : is_Ultralinear L₁) (h₂ : is_Ultralinear L₂) :
    is_Ultralinear (L₁ * L₂) := by
  obtain ⟨k₁, hk₁⟩ := is_Ultralinear_iff_exists_rank.mp h₁
  obtain ⟨k₂, hk₂⟩ := is_Ultralinear_iff_exists_rank.mp h₂
  exact is_Ultralinear_iff_exists_rank.mpr ⟨max k₁ k₂ + 1, is_Ultralinear_rank_mul hk₁ hk₂⟩

/-- Ultralinear languages are closed under concatenation (`ClosedUnderConcatenation`). -/
public theorem Ultralinear_closedUnderConcatenation :
    ClosedUnderConcatenation (@is_Ultralinear T) :=
  fun _ _ h₁ h₂ => is_Ultralinear_mul h₁ h₂

end
