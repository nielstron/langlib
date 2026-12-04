module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.DeterministicFiniteTurn.Closure
public import Langlib.Classes.DeterministicContextFree.Definition
public import Langlib.Examples.A2nBnPosStar
import Langlib.Automata.DeterministicPushdown.Basics.Determinism
import Langlib.Classes.DeterministicContextFree.Examples.A2nBnPosStar
import Langlib.Classes.DeterministicContextFree.Closure.Bijection

@[expose]
public section

/-! # Finite-Turn DPDAs Are Strictly Contained in Deterministic Context-Free Languages

Over any nontrivial finite alphabet (`[Nontrivial T]` / `2 ≤ Fintype.card T`), the deterministic
context-free language
`quotientNumerator = {false^{2(n+1)} true^{n+1} | n : ℕ}^*`
(`DCFA2nBnPosStar.DCF_quotientNumerator`) cannot be recognized by a `k`-turn DPDA for any finite
turn bound `k : ℕ`:
- Every block `false^{2N} true^N` forces an unboundedly tall stack comparison unless a phase change
  occurs;
- In an even (non-shrinking) phase, only the top stack symbol is ever inspected, so a sufficiently
  long `true^N` suffix pumps down;
- In an odd (non-growing) phase starting from stack height `H`, at most `H` pops can occur, so a
  sufficiently long `true^N` suffix visits the same `(state, topSymbol, stackHeight)` twice without
  popping and shortcuts to a shorter `true` block;
- Consequently, along repeated blocks `quotientNumerator` forces strictly more than `k` turns for
  every `k`, proving `FiniteTurnDPDA.Class ⊂ DCF`.
-/

open Language PDA Relation

/-! ## Inclusion `FiniteTurnDPDA ⊆ DCF` -/

section Inclusion

variable {T : Type} [Fintype T]

public theorem kTurnDPDA_subclass_DCF (k : ℕ) :
    kTurnDPDA.Class (T := T) k ⊆ DCF :=
  fun _ h => is_DPDA_of_is_kTurnDPDA h

public theorem FiniteTurnDPDA_subclass_DCF :
    FiniteTurnDPDA.Class (T := T) ⊆ DCF :=
  fun _ h => is_DPDA_of_is_FiniteTurnDPDA h

end Inclusion

/-! ## Combinatorial Properties of `quotientNumerator = {false^{2(n+1)} true^{n+1}}*` -/

namespace FiniteTurnSeparation

private def blockWord (N : ℕ) : List Bool :=
  List.replicate (2 * N) false ++ List.replicate N true

private theorem blockWord_mem_leftBlock {N : ℕ} (hN : 1 ≤ N) :
    blockWord N ∈ quotientLeftBlock :=
  ⟨N - 1, by simp [blockWord, Nat.sub_add_cancel hN]⟩

private theorem blockWord_mem_numerator {N : ℕ} (hN : 1 ≤ N) :
    blockWord N ∈ quotientNumerator := by
  change blockWord N ∈ KStar.kstar quotientLeftBlock
  rw [Language.mem_kstar]
  exact ⟨[blockWord N], by simp, fun y hy => by
    rcases List.mem_singleton.mp hy with rfl
    exact blockWord_mem_leftBlock hN⟩

private theorem blockWord_cons {N : ℕ} (hN : 1 ≤ N) :
    ∃ tail : List Bool, blockWord N = false :: tail := by
  have h2 : 1 ≤ 2 * N := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * N ≠ 0)
  exact ⟨List.replicate m false ++ List.replicate N true, by simp [blockWord, hm, List.replicate_succ]⟩

private theorem leftBlock_starts_with_false {w : List Bool} (hw : w ∈ quotientLeftBlock) :
    ∃ tail, w = false :: tail := by
  rcases hw with ⟨n, rfl⟩
  exact ⟨List.replicate (2 * n + 1) false ++ List.replicate (n + 1) true, by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ, List.cons_append]⟩

private theorem kstar_leftBlock_nil_or_false {w : List Bool}
    (hw : w ∈ quotientNumerator) :
    w = [] ∨ ∃ tail, w = false :: tail := by
  change w ∈ KStar.kstar quotientLeftBlock at hw
  rw [Language.mem_kstar] at hw
  rcases hw with ⟨blocks, rfl, hblocks⟩
  induction blocks with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
      by_cases hb : b = []
      · subst hb
        exact ih fun y hy => hblocks y (List.mem_cons_of_mem _ hy)
      · obtain ⟨tail, hbt⟩ := leftBlock_starts_with_false (hblocks b List.mem_cons_self)
        exact Or.inr ⟨tail ++ bs.flatten, by simp [hbt]⟩

/-- Count leading `false`s in a `Bool` word. -/
private def leadFalse : List Bool → ℕ
  | [] => 0
  | false :: xs => leadFalse xs + 1
  | true :: _ => 0

private theorem leadFalse_replicate_false_append (m : ℕ) (rest : List Bool)
    (hrest : rest = [] ∨ ∃ t, rest = true :: t) :
    leadFalse (List.replicate m false ++ rest) = m := by
  induction m with
  | zero =>
      rcases hrest with rfl | ⟨t, rfl⟩ <;> rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, leadFalse]
      omega

private theorem leftBlock_prefix_unique {b₁ b₂ rest₁ rest₂ : List Bool}
    (hb₁ : b₁ ∈ quotientLeftBlock) (hb₂ : b₂ ∈ quotientLeftBlock)
    (_hr₁ : rest₁ = [] ∨ ∃ t, rest₁ = false :: t)
    (_hr₂ : rest₂ = [] ∨ ∃ t, rest₂ = false :: t)
    (heq : b₁ ++ rest₁ = b₂ ++ rest₂) :
    b₁ = b₂ ∧ rest₁ = rest₂ := by
  rcases hb₁ with ⟨n₁, rfl⟩
  rcases hb₂ with ⟨n₂, rfl⟩
  have hl₁ : leadFalse ((List.replicate (2 * (n₁ + 1)) false ++ List.replicate (n₁ + 1) true) ++ rest₁) =
      2 * (n₁ + 1) := by
    rw [List.append_assoc]
    exact leadFalse_replicate_false_append (2 * (n₁ + 1)) _
      (Or.inr ⟨List.replicate n₁ true ++ rest₁, by simp [List.replicate_succ]⟩)
  have hl₂ : leadFalse ((List.replicate (2 * (n₂ + 1)) false ++ List.replicate (n₂ + 1) true) ++ rest₂) =
      2 * (n₂ + 1) := by
    rw [List.append_assoc]
    exact leadFalse_replicate_false_append (2 * (n₂ + 1)) _
      (Or.inr ⟨List.replicate n₂ true ++ rest₂, by simp [List.replicate_succ]⟩)
  have hn : n₁ = n₂ := by
    have hlead := hl₁.symm.trans ((congrArg leadFalse heq).trans hl₂)
    omega
  subst hn
  refine ⟨rfl, ?_⟩
  simpa using heq

/-- Crucial right-residual invariance of `quotientNumerator` on non-empty `false`-initial words:
appending `false :: rest` after any `w₀ ∈ quotientNumerator` preserves membership in both
directions! -/
private theorem quotientNumerator_append_false_iff {w₀ : List Bool}
    (hw₀ : w₀ ∈ quotientNumerator) (rest : List Bool) :
    w₀ ++ (false :: rest) ∈ quotientNumerator ↔ (false :: rest) ∈ quotientNumerator := by
  change w₀ ∈ KStar.kstar quotientLeftBlock at hw₀
  rw [Language.mem_kstar] at hw₀
  rcases hw₀ with ⟨blocks₁, rfl, hb₁⟩
  constructor
  · induction blocks₁ with
    | nil =>
        intro h
        simpa using h
    | cons b₁ bs₁ ih =>
        intro hmem
        have hb₁Mem : b₁ ∈ quotientLeftBlock := hb₁ b₁ List.mem_cons_self
        have hbs₁ : ∀ y ∈ bs₁, y ∈ quotientLeftBlock :=
          fun y hy => hb₁ y (List.mem_cons_of_mem _ hy)
        change (b₁ :: bs₁).flatten ++ (false :: rest) ∈ KStar.kstar quotientLeftBlock at hmem
        rw [Language.mem_kstar] at hmem
        rcases hmem with ⟨blocks₂, hflat₂, hb₂⟩
        -- Drop any empty blocks from `blocks₂` so its first block is in `quotientLeftBlock`
        have hexNonempty : ∃ b₂ rest₂,
            b₂ ∈ quotientLeftBlock ∧ rest₂ ∈ quotientNumerator ∧
            (b₁ ++ (bs₁.flatten ++ (false :: rest))) = b₂ ++ rest₂ := by
          clear ih hb₁ hbs₁
          induction blocks₂ with
          | nil =>
              obtain ⟨t, ht⟩ := leftBlock_starts_with_false hb₁Mem
              simp [ht] at hflat₂
          | cons c cs ih₂ =>
              have hcMem := hb₂ c List.mem_cons_self
              have hcs : ∀ y ∈ cs, y ∈ quotientLeftBlock :=
                fun y hy => hb₂ y (List.mem_cons_of_mem _ hy)
              refine ⟨c, cs.flatten, hcMem, ?_, ?_⟩
              · change cs.flatten ∈ KStar.kstar quotientLeftBlock
                rw [Language.mem_kstar]
                exact ⟨cs, rfl, hcs⟩
              · simpa [List.append_assoc] using hflat₂
        obtain ⟨b₂, rest₂, hb₂Mem, hrest₂Mem, heq⟩ := hexNonempty
        have hr₁False : ∃ t, bs₁.flatten ++ (false :: rest) = false :: t := by
          have hbsNum : bs₁.flatten ∈ quotientNumerator := by
            change bs₁.flatten ∈ KStar.kstar quotientLeftBlock
            rw [Language.mem_kstar]
            exact ⟨bs₁, rfl, hbs₁⟩
          rcases kstar_leftBlock_nil_or_false hbsNum with hnil | ⟨t, ht⟩
          · exact ⟨rest, by simp [hnil]⟩
          · exact ⟨t ++ (false :: rest), by simp [ht]⟩
        obtain ⟨_, htailEq⟩ := leftBlock_prefix_unique hb₁Mem hb₂Mem
          (Or.inr hr₁False) (kstar_leftBlock_nil_or_false hrest₂Mem) heq
        apply ih hbs₁
        simpa [← htailEq, List.append_assoc] using hrest₂Mem
  · intro hrest
    change (false :: rest) ∈ KStar.kstar quotientLeftBlock at hrest
    rw [Language.mem_kstar] at hrest
    rcases hrest with ⟨blocks₂, hflat₂, hb₂⟩
    change blocks₁.flatten ++ (false :: rest) ∈ KStar.kstar quotientLeftBlock
    rw [Language.mem_kstar]
    refine ⟨blocks₁ ++ blocks₂, ?_, ?_⟩
    · simp [List.flatten_append, ← hflat₂]
    · intro y hy
      rcases List.mem_append.mp hy with h₁ | h₂
      · exact hb₁ y h₁
      · exact hb₂ y h₂

/-- `false^{2N} true^m ∉ quotientNumerator` whenever `1 ≤ N` and `m < N`. -/
private theorem replicate_false_true_not_mem_of_lt {N m : ℕ}
    (_hN : 1 ≤ N) (hm : m < N) :
    List.replicate (2 * N) false ++ List.replicate m true ∉ quotientNumerator := by
  intro hmem
  change _ ∈ KStar.kstar quotientLeftBlock at hmem
  rw [Language.mem_kstar] at hmem
  rcases hmem with ⟨blocks, hflat, hblocks⟩
  cases blocks with
  | nil =>
      have hlen := congrArg List.length hflat
      simp only [List.length_append, List.length_replicate, List.flatten_nil, List.length_nil] at hlen
      omega
  | cons b₁ bs =>
      have hb₁ : b₁ ∈ quotientLeftBlock := hblocks b₁ List.mem_cons_self
      rcases hb₁ with ⟨n₁, rfl⟩
      simp only [List.flatten_cons] at hflat
      have hlLHS : leadFalse (List.replicate (2 * N) false ++ List.replicate m true) = 2 * N := by
        cases m with
        | zero => exact leadFalse_replicate_false_append (2 * N) [] (Or.inl rfl)
        | succ m' =>
            exact leadFalse_replicate_false_append (2 * N) _
              (Or.inr ⟨List.replicate m' true, by simp [List.replicate_succ]⟩)
      have hlRHS : leadFalse
          ((List.replicate (2 * (n₁ + 1)) false ++ List.replicate (n₁ + 1) true) ++ bs.flatten) =
          2 * (n₁ + 1) := by
        rw [List.append_assoc]
        exact leadFalse_replicate_false_append (2 * (n₁ + 1)) _
          (Or.inr ⟨List.replicate n₁ true ++ bs.flatten, by simp [List.replicate_succ]⟩)
      have hN_eq : N = n₁ + 1 := by
        have hlead := hlLHS.symm.trans ((congrArg leadFalse hflat).trans hlRHS)
        omega
      have hlen := congrArg List.length hflat
      simp only [List.length_append, List.length_replicate] at hlen
      omega

/-! ## Generic PDA & Phase-Stamped DPDA Run Splitting Lemmas -/

section PDALemmas

variable {Q S : Type} [Fintype Q] [Fintype S]

private theorem pda_reaches_input_len_le {T : Type} [Fintype T] {P : PDA Q T S}
    {c₁ c₂ : PDA.conf P} (h : P.Reaches c₁ c₂) :
    c₂.input.length ≤ c₁.input.length := by
  induction h with
  | refl => exact le_rfl
  | @tail d e _ hstep ih =>
      rcases d with ⟨q, din, dstk⟩
      cases dstk with
      | nil => simp [PDA.Reaches₁, PDA.step] at hstep
      | cons Z rest =>
          rcases PDA.reaches₁_push hstep with ⟨a, tail, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, _⟩
          · simp only [List.length_cons] at ih ⊢; omega
          · exact ih

private theorem pda_reaches_split_input {T : Type} [Fintype T] {P : PDA Q T S}
    {q₁ q₂ : Q} {u v : List T} {γ₁ γ₂ : List S}
    (h : P.Reaches ⟨q₁, u ++ v, γ₁⟩ ⟨q₂, [], γ₂⟩) :
    ∃ pm δm, P.Reaches ⟨q₁, u, γ₁⟩ ⟨pm, [], δm⟩ ∧ P.Reaches ⟨pm, v, δm⟩ ⟨q₂, [], γ₂⟩ := by
  generalize hc₁ : (⟨q₁, u ++ v, γ₁⟩ : PDA.conf P) = c₁ at h
  induction h using ReflTransGen.head_induction_on generalizing q₁ u γ₁ with
  | refl =>
      obtain ⟨rfl, huv, rfl⟩ := PDA.conf.mk.inj hc₁
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
      exact ⟨q₁, γ₁, ReflTransGen.refl, ReflTransGen.refl⟩
  | @head d e hstep hrest ih =>
      subst hc₁
      cases u with
      | nil =>
          exact ⟨q₁, γ₁, ReflTransGen.refl, ReflTransGen.head hstep hrest⟩
      | cons a u' =>
          cases γ₁ with
          | nil => simp [PDA.Reaches₁, PDA.step] at hstep
          | cons Z rest =>
              simp only [List.cons_append] at hstep
              rcases PDA.reaches₁_push hstep with ⟨b, tail, p', β, hinp, rfl, hmem⟩ | ⟨p', β, rfl, hmem⟩
              · obtain ⟨rfl, rfl⟩ := List.cons.inj hinp
                have hs₁ : P.Reaches₁ ⟨q₁, a :: u', Z :: rest⟩ ⟨p', u', β ++ rest⟩ :=
                  Or.inl ⟨p', β, hmem, rfl⟩
                obtain ⟨pm, δm, hr₁, hr₂⟩ := ih rfl
                exact ⟨pm, δm, ReflTransGen.head hs₁ hr₁, hr₂⟩
              · have hs₁ : P.Reaches₁ ⟨q₁, a :: u', Z :: rest⟩ ⟨p', a :: u', β ++ rest⟩ :=
                  Or.inr ⟨p', β, hmem, rfl⟩
                obtain ⟨pm, δm, hr₁, hr₂⟩ := ih (q₁ := p') (u := a :: u') (γ₁ := β ++ rest) rfl
                exact ⟨pm, δm, ReflTransGen.head hs₁ hr₁, hr₂⟩

private theorem pda_reaches_concat_input {T : Type} [Fintype T] {P : PDA Q T S}
    {q₁ q₂ q₃ : Q} {u v : List T} {γ₁ γ₂ γ₃ : List S}
    (h₁ : P.Reaches ⟨q₁, u, γ₁⟩ ⟨q₂, [], γ₂⟩)
    (h₂ : P.Reaches ⟨q₂, v, γ₂⟩ ⟨q₃, [], γ₃⟩) :
    P.Reaches ⟨q₁, u ++ v, γ₁⟩ ⟨q₃, [], γ₃⟩ := by
  have h₁' : P.Reaches ⟨q₁, u ++ v, γ₁⟩ ⟨q₂, v, γ₂⟩ := by
    simpa [PDA.conf.appendInput] using
      (PDA.unconsumed_input (r₁ := ⟨q₁, u, γ₁⟩) (r₂ := ⟨q₂, [], γ₂⟩) v).mp h₁
  exact h₁'.trans h₂

/-- Decompose a run on `List.replicate N true` into `N + 1` checkpoints. -/
private theorem pda_replicate_checkpoints {P : PDA Q Bool S}
    {p₀ q₁ : Q} {δ₀ γ₁ : List S} :
    ∀ (N : ℕ), P.Reaches ⟨p₀, List.replicate N true, δ₀⟩ ⟨q₁, [], γ₁⟩ →
      ∃ (ps : Fin (N + 1) → Q) (δs : Fin (N + 1) → List S),
        ps 0 = p₀ ∧ δs 0 = δ₀ ∧
        (∀ m : Fin N, P.Reaches ⟨ps m.castSucc, [true], δs m.castSucc⟩ ⟨ps m.succ, [], δs m.succ⟩) ∧
        P.Reaches ⟨ps (Fin.last N), [], δs (Fin.last N)⟩ ⟨q₁, [], γ₁⟩
  | 0, h =>
      ⟨fun _ => p₀, fun _ => δ₀, rfl, rfl, fun m => Fin.elim0 m, h⟩
  | N + 1, h => by
      have h' : P.Reaches ⟨p₀, [true] ++ List.replicate N true, δ₀⟩ ⟨q₁, [], γ₁⟩ := by
        simpa [List.replicate_succ] using h
      obtain ⟨p₁, δ₁, hfirst, hrest⟩ := pda_reaches_split_input h'
      obtain ⟨ps', δs', hp0, hδ0, hsteps, hlast⟩ := pda_replicate_checkpoints N hrest
      refine ⟨Fin.cons p₀ ps', Fin.cons δ₀ δs', rfl, rfl, ?_, ?_⟩
      · intro m
        refine Fin.cases ?_ ?_ m
        · simpa [hp0, hδ0] using hfirst
        · intro m'
          simpa using hsteps m'
      · rw [show Fin.last (N + 1) = (Fin.last N).succ from rfl, Fin.cons_succ, Fin.cons_succ]
        exact hlast

private theorem checkpoints_segment {P : PDA Q Bool S} {N : ℕ}
    {ps : Fin (N + 1) → Q} {δs : Fin (N + 1) → List S}
    (hsteps : ∀ m : Fin N,
      P.Reaches ⟨ps m.castSucc, [true], δs m.castSucc⟩ ⟨ps m.succ, [], δs m.succ⟩) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N),
      P.Reaches ⟨ps ⟨i, by omega⟩, List.replicate (j - i) true, δs ⟨i, by omega⟩⟩
        ⟨ps ⟨j, by omega⟩, [], δs ⟨j, by omega⟩⟩ := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
      simp only [Nat.add_zero, Nat.sub_self, List.replicate_zero]
      exact ReflTransGen.refl
  | succ d ih =>
      have hd : i + d ≤ N := by omega
      have hprev := ih (Nat.le_add_right i d) hd
      have hstep := hsteps ⟨i + d, by omega⟩
      have hcomb := pda_reaches_concat_input hprev hstep
      have hrep : List.replicate (i + d - i) true ++ [true] =
          List.replicate (i + (d + 1) - i) true := by
        have h1 : i + d - i = d := by omega
        have h2 : i + (d + 1) - i = d + 1 := by omega
        rw [h1, h2, List.replicate_succ']
      rwa [hrep] at hcomb

private theorem checkpoint_stack_nonempty {P : PDA Q Bool S} {N : ℕ}
    {ps : Fin (N + 1) → Q} {δs : Fin (N + 1) → List S}
    (hsteps : ∀ m : Fin N,
      P.Reaches ⟨ps m.castSucc, [true], δs m.castSucc⟩ ⟨ps m.succ, [], δs m.succ⟩)
    (m : Fin N) : δs m.castSucc ≠ [] := by
  intro hnil
  have h := hsteps m
  rw [hnil] at h
  obtain ⟨hbad, _, _⟩ := PDA.reaches_on_empty_stack h
  cases hbad

end PDALemmas

/-! ## Phase Monotonicity, Even-Phase Top-Locality, and Odd-Phase Height Monotonicity -/

section StampPhaseLemmas

variable {Q₀ S : Type} [Fintype Q₀] [Fintype S]

private theorem stamp_reaches_phase_le (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {c₁ c₂ : PDA.conf (M₀.stampTurns k).toPDA}
    (h : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA c₁ c₂) :
    c₁.state.2.val ≤ c₂.state.2.val := by
  induction h with
  | refl => exact le_rfl
  | @tail d e _ hstep ih =>
      obtain ⟨_, _, _, _, _, _, hph⟩ := M₀.stampTurns_step_info k hstep
      rcases hph with ⟨_, htEq⟩ | ⟨_, _, hsucc⟩
      · rw [htEq]; exact ih
      · omega

private theorem stamp_conf_phase_le (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {q₁ q₂ : Q₀ × Fin (k + 1)} {w₁ w₂ : List Bool} {γ₁ γ₂ : List S}
    (h : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨q₁, w₁, γ₁⟩ ⟨q₂, w₂, γ₂⟩) :
    q₁.2.val ≤ q₂.2.val :=
  stamp_reaches_phase_le M₀ k h

private theorem stamp_step_strip_bottom (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {q₁ q₂ : Q₀ × Fin (k + 1)} {w₁ w₂ : List Bool} {Z : S}
    {topRest bottom out : List S}
    (hstep : @PDA.Reaches₁ (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨q₁, w₁, Z :: (topRest ++ bottom)⟩ ⟨q₂, w₂, out⟩) :
    ∃ β : List S, out = (β ++ topRest) ++ bottom ∧
      @PDA.Reaches₁ (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
        ⟨q₁, w₁, Z :: topRest⟩ ⟨q₂, w₂, β ++ topRest⟩ ∧
      @PDA.Reaches₁ (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
        ⟨q₁, w₁, [Z]⟩ ⟨q₂, w₂, β⟩ := by
  rcases PDA.reaches₁_push hstep with ⟨a, tail, p', β, rfl, hout, hmem⟩ | ⟨p', β, hout, hmem⟩
  · obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hout
    exact ⟨β, by simp [List.append_assoc],
      Or.inl ⟨q₂, β, hmem, rfl⟩,
      Or.inl ⟨q₂, β, hmem, by simp⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hout
    refine ⟨β, by simp [List.append_assoc], ?_, ?_⟩
    · cases w₂ with
      | nil => exact ⟨q₂, β, hmem, rfl⟩
      | cons a tail => exact Or.inr ⟨q₂, β, hmem, rfl⟩
    · cases w₂ with
      | nil => exact ⟨q₂, β, hmem, by simp⟩
      | cons a tail => exact Or.inr ⟨q₂, β, hmem, by simp⟩

/-- In a constant even phase of `M₀.stampTurns k`, no step pops the initial top symbol, so an
arbitrary bottom stack suffix `bottom` can be stripped and replaced! -/
private theorem stamp_even_strip_bottom (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {q₁ q₂ : Q₀ × Fin (k + 1)} {w₁ w₂ : List Bool} {top bottom out : List S}
    (htEq : q₁.2 = q₂.2) (heven : q₁.2.val % 2 = 0) (htop : top ≠ [])
    (h : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨q₁, w₁, top ++ bottom⟩ ⟨q₂, w₂, out⟩) :
    ∃ topOut : List S, topOut ≠ [] ∧ out = topOut ++ bottom ∧
      @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
        ⟨q₁, w₁, top⟩ ⟨q₂, w₂, topOut⟩ := by
  generalize hc₁ : (⟨q₁, w₁, top ++ bottom⟩ : PDA.conf (M₀.stampTurns k).toPDA) = c₁ at h
  induction h using ReflTransGen.head_induction_on generalizing q₁ w₁ top with
  | refl =>
      obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hc₁
      exact ⟨top, htop, rfl, ReflTransGen.refl⟩
  | @head d e hstep hrest ih =>
      subst hc₁
      cases top with
      | nil => exact False.elim (htop rfl)
      | cons Z topRest =>
          rcases e with ⟨qe, we, oute⟩
          simp only [List.cons_append] at hstep
          obtain ⟨β, rfl, hsTop, hsSingle⟩ := stamp_step_strip_bottom M₀ k hstep
          have hle₁ := stamp_conf_phase_le M₀ k (ReflTransGen.single hsSingle)
          have hle₂ := stamp_conf_phase_le M₀ k hrest
          have hqeEq : qe.2 = q₂.2 := Fin.ext (by have := congrArg Fin.val htEq; omega)
          obtain ⟨_, Z', rest', β', hZ', hβ', hph⟩ := M₀.stampTurns_step_info k hsSingle
          obtain ⟨_, rfl⟩ := List.cons.inj hZ'
          simp only [List.append_nil] at hβ'
          subst hβ'
          have hfit : DPDA.fitsPhase q₁.2.val β = true := by
            rcases hph with ⟨hf, _⟩ | ⟨_, _, hsucc⟩
            · exact hf
            · exfalso
              have h1 := congrArg Fin.val htEq
              have h2 := congrArg Fin.val hqeEq
              dsimp only at hsucc
              omega
          have hβpos : 1 ≤ β.length := by
            unfold DPDA.fitsPhase at hfit
            simp [heven] at hfit
            exact hfit
          have hnextNe : β ++ topRest ≠ [] := by
            intro hnil
            have : (β ++ topRest).length = 0 := congrArg List.length hnil
            simp only [List.length_append] at this; omega
          obtain ⟨topOut, hne, houtEq, hsub⟩ :=
            ih hqeEq (hqeEq.trans htEq.symm ▸ heven) hnextNe rfl
          exact ⟨topOut, hne, houtEq, ReflTransGen.head hsTop hsub⟩

/-- In a constant odd phase of `M₀.stampTurns k`, stack height never increases. -/
private theorem stamp_odd_stack_len_le (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {c₁ c₂ : PDA.conf (M₀.stampTurns k).toPDA}
    (htEq : c₁.state.2 = c₂.state.2) (hodd : c₁.state.2.val % 2 = 1)
    (h : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA c₁ c₂) :
    c₂.stack.length ≤ c₁.stack.length := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head d e hstep hrest ih =>
      have hle₁ := stamp_reaches_phase_le M₀ k (ReflTransGen.single hstep)
      have hle₂ := stamp_reaches_phase_le M₀ k hrest
      have heEq : e.state.2 = c₂.state.2 := Fin.ext (by have := congrArg Fin.val htEq; omega)
      obtain ⟨_, Z, rest, β, hdStk, heStk, hph⟩ := M₀.stampTurns_step_info k hstep
      have hfit : DPDA.fitsPhase d.state.2.val β = true := by
        rcases hph with ⟨hf, _⟩ | ⟨_, _, hsucc⟩
        · exact hf
        · exfalso
          have h1 := congrArg Fin.val htEq
          have h2 := congrArg Fin.val heEq
          omega
      have hβle : β.length ≤ 1 := by
        unfold DPDA.fitsPhase at hfit
        have hfalse : (d.state.2.val % 2 == 0) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp [hfalse] at hfit
        exact hfit
      have hih := ih heEq (heEq.trans htEq.symm ▸ hodd)
      rw [hdStk, List.length_cons]
      rw [heStk, List.length_append] at hih
      omega

/-- In a constant odd phase of `M₀.stampTurns k`, if the ending stack height equals the starting
stack height, then ZERO pops occurred along the run, so the stack tail is identical! -/
private theorem stamp_odd_same_len_eq_tail (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {c₁ c₂ : PDA.conf (M₀.stampTurns k).toPDA}
    (htEq : c₁.state.2 = c₂.state.2) (hodd : c₁.state.2.val % 2 = 1)
    (hlen : c₂.stack.length = c₁.stack.length)
    (h : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA c₁ c₂) :
    c₂.stack.tail = c₁.stack.tail := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | @head d e hstep hrest ih =>
      have hle₁ := stamp_reaches_phase_le M₀ k (ReflTransGen.single hstep)
      have hle₂ := stamp_reaches_phase_le M₀ k hrest
      have heEq : e.state.2 = c₂.state.2 := Fin.ext (by have := congrArg Fin.val htEq; omega)
      obtain ⟨_, Z, rest, β, hdStk, heStk, hph⟩ := M₀.stampTurns_step_info k hstep
      have hfit : DPDA.fitsPhase d.state.2.val β = true := by
        rcases hph with ⟨hf, _⟩ | ⟨_, _, hsucc⟩
        · exact hf
        · exfalso
          have h1 := congrArg Fin.val htEq
          have h2 := congrArg Fin.val heEq
          omega
      have hβle : β.length ≤ 1 := by
        unfold DPDA.fitsPhase at hfit
        have hfalse : (d.state.2.val % 2 == 0) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp [hfalse] at hfit
        exact hfit
      have hrestLe := stamp_odd_stack_len_le M₀ k heEq (heEq.trans htEq.symm ▸ hodd) hrest
      have hβ1 : β.length = 1 := by
        rw [hdStk, List.length_cons] at hlen
        rw [heStk, List.length_append] at hrestLe
        omega
      cases β with
      | nil => simp at hβ1
      | cons Y βtl =>
          cases βtl with
          | cons _ _ => simp at hβ1
          | nil =>
              have heLen : c₂.stack.length = e.stack.length := by
                rw [hlen, hdStk, heStk]; simp
              have htailEq := ih heEq (heEq.trans htEq.symm ▸ hodd) heLen
              rw [htailEq, heStk, hdStk]
              rfl

/-! ## Synchronized Residual Configurations & Inductive Turn Lower Bound -/

private def SyncedAt (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    (q : Q₀ × Fin (k + 1)) (γ : List S) : Prop :=
  ∀ rest : List Bool,
    (∃ qf ∈ (M₀.stampTurns k).final_states, ∃ γf : List S,
      @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
        ⟨q, false :: rest, γ⟩ ⟨qf, [], γf⟩) ↔
    (false :: rest) ∈ quotientNumerator

private theorem syncedAt_of_initial_eps (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    (hAccept : (M₀.stampTurns k).acceptsByFinalState = quotientNumerator)
    {q₀ : Q₀ × Fin (k + 1)} {γ₀ : List S}
    (hreach : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨(M₀.stampTurns k).initial_state, [], [(M₀.stampTurns k).start_symbol]⟩ ⟨q₀, [], γ₀⟩) :
    SyncedAt M₀ k q₀ γ₀ := by
  intro rest
  rw [← hAccept]
  have hlifted : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨(M₀.stampTurns k).initial_state, false :: rest, [(M₀.stampTurns k).start_symbol]⟩
      ⟨q₀, false :: rest, γ₀⟩ := by
    simpa [PDA.conf.appendInput] using
      (PDA.unconsumed_input
        (r₁ := ⟨(M₀.stampTurns k).initial_state, [], [(M₀.stampTurns k).start_symbol]⟩)
        (r₂ := ⟨q₀, [], γ₀⟩) (false :: rest)).mp hreach
  constructor
  · rintro ⟨qf, hqf, γf, hr⟩
    exact ⟨qf, hqf, γf, hlifted.trans hr⟩
  · rintro ⟨qf, hqf, γf, hfull⟩
    rcases (M₀.stampTurns k).toPDA_reaches_comparable hlifted hfull with hfwd | hbwd
    · exact ⟨qf, hqf, γf, hfwd⟩
    · have hlen := pda_reaches_input_len_le hbwd
      simp at hlen

private theorem syncedAt_step_block (M₀ : DPDA Q₀ Bool S) (k : ℕ)
    {q q₁ : Q₀ × Fin (k + 1)} {γ γ₁ : List S} {N : ℕ}
    (hN : 1 ≤ N) (hsync : SyncedAt M₀ k q γ)
    (hrun : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨q, blockWord N, γ⟩ ⟨q₁, [], γ₁⟩) :
    SyncedAt M₀ k q₁ γ₁ := by
  intro rest
  obtain ⟨uTail, huEq⟩ := blockWord_cons hN
  have hlifted : @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
      ⟨q, blockWord N ++ (false :: rest), γ⟩ ⟨q₁, false :: rest, γ₁⟩ := by
    simpa [PDA.conf.appendInput] using
      (PDA.unconsumed_input (r₁ := ⟨q, blockWord N, γ⟩) (r₂ := ⟨q₁, [], γ₁⟩)
        (false :: rest)).mp hrun
  have hmemIff : blockWord N ++ (false :: rest) ∈ quotientNumerator ↔
      (false :: rest) ∈ quotientNumerator :=
    quotientNumerator_append_false_iff (blockWord_mem_numerator hN) rest
  rw [← hmemIff, huEq, List.cons_append, ← hsync (uTail ++ (false :: rest))]
  rw [huEq, List.cons_append] at hlifted
  constructor
  · rintro ⟨qf, hqf, γf, hr⟩
    exact ⟨qf, hqf, γf, hlifted.trans hr⟩
  · rintro ⟨qf, hqf, γf, hfull⟩
    rcases (M₀.stampTurns k).toPDA_reaches_comparable hlifted hfull with hfwd | hbwd
    · exact ⟨qf, hqf, γf, hfwd⟩
    · have hlen := pda_reaches_input_len_le hbwd
      simp at hlen

private theorem no_syncedAt (M₀ : DPDA Q₀ Bool S) (k : ℕ) :
    ∀ (r : ℕ) (q : Q₀ × Fin (k + 1)) (γ : List S),
      k - q.2.val = r → ¬ SyncedAt M₀ k q γ := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro q γ hr hsync
      -- Either some block `blockWord N` (`N ≥ 1`) advances phase, or all stay in `q.2`!
      by_cases hadv : ∃ (N : ℕ) (_ : 1 ≤ N) (q₁ : Q₀ × Fin (k + 1)) (γ₁ : List S),
          q₁ ∈ (M₀.stampTurns k).final_states ∧
          @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
            ⟨q, blockWord N, γ⟩ ⟨q₁, [], γ₁⟩ ∧
          q.2.val < q₁.2.val
      · obtain ⟨N, hN, q₁, γ₁, _, hrun, hlt⟩ := hadv
        have hq₁Lt : q₁.2.val ≤ k := Nat.lt_succ_iff.mp q₁.2.isLt
        have hr' : k - q₁.2.val < r := by omega
        exact ih (k - q₁.2.val) hr' q₁ γ₁ rfl (syncedAt_step_block M₀ k hN hsync hrun)
      · -- Every `N ≥ 1` has an accepting run from `(q, γ)` staying in constant phase `q.2`!
        have hconst : ∀ N : ℕ, 1 ≤ N →
            ∃ (q₁ : Q₀ × Fin (k + 1)) (γ₁ : List S),
              q₁ ∈ (M₀.stampTurns k).final_states ∧
              @PDA.Reaches (Q₀ × Fin (k + 1)) Bool S _ _ _ (M₀.stampTurns k).toPDA
                ⟨q, blockWord N, γ⟩ ⟨q₁, [], γ₁⟩ ∧
              q.2 = q₁.2 := by
          intro N hN
          obtain ⟨uTail, huEq⟩ := blockWord_cons hN
          have hmem : false :: uTail ∈ quotientNumerator := huEq ▸ blockWord_mem_numerator hN
          obtain ⟨q₁, hq₁Fin, γ₁, hrun⟩ := (hsync uTail).mpr hmem
          rw [← huEq] at hrun
          have hle := stamp_conf_phase_le M₀ k hrun
          have hnotLt : ¬ q.2.val < q₁.2.val := fun hlt =>
            hadv ⟨N, hN, q₁, γ₁, hq₁Fin, hrun, hlt⟩
          exact ⟨q₁, γ₁, hq₁Fin, hrun, Fin.ext (by omega)⟩
        rcases Nat.mod_two_eq_zero_or_one q.2.val with heven | hodd
        · -- EVEN PHASE: top-symbol locality on `true^N`!
          let Q := Q₀ × Fin (k + 1)
          let N := Fintype.card Q * Fintype.card S + 1
          have hN : 1 ≤ N := by dsimp [N]; omega
          obtain ⟨q₁, γ₁, hq₁Fin, hrun, htEq⟩ := hconst N hN
          obtain ⟨p₀, δ₀, hfalseRun, htrueRun⟩ := pda_reaches_split_input hrun
          obtain ⟨ps, δs, hp0, hδ0, hsteps, hlast⟩ := pda_replicate_checkpoints N htrueRun
          have hne_m : ∀ m : Fin N, δs m.castSucc ≠ [] :=
            checkpoint_stack_nonempty hsteps
          have hcardLt : Fintype.card (Q × S) < Fintype.card (Fin N) := by
            simp [Fintype.card_prod, Fintype.card_fin, N, Q]
          obtain ⟨i, j, hijNe, hpairEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun m : Fin N => (ps m.castSucc, (δs m.castSucc).head (hne_m m))) hcardLt
          wlog hijLt : i.val < j.val generalizing i j
          · exact this j i hijNe.symm hpairEq.symm (by omega)
          obtain ⟨hpEq, hheadEq⟩ := Prod.mk.inj hpairEq
          -- Construct the suffix run from `j` to `(q₁, [], γ₁)`
          have hjToEnd : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨ps ⟨j.val, by omega⟩, List.replicate (N - j.val) true, δs ⟨j.val, by omega⟩⟩
              ⟨q₁, [], γ₁⟩ := by
            have hseg := checkpoints_segment hsteps j.val N (by omega) le_rfl
            simpa only [List.append_nil] using pda_reaches_concat_input hseg hlast
          have hprefixToJ : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨q, List.replicate (2 * N) false ++ List.replicate j.val true, γ⟩
              ⟨ps ⟨j.val, by omega⟩, [], δs ⟨j.val, by omega⟩⟩ := by
            have h0j := checkpoints_segment hsteps 0 j.val (Nat.zero_le _) (by omega)
            rw [Nat.sub_zero] at h0j
            have h0j' : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
                ⟨p₀, List.replicate j.val true, δ₀⟩
                ⟨ps ⟨j.val, by omega⟩, [], δs ⟨j.val, by omega⟩⟩ := by
              simpa [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, hp0, hδ0] using h0j
            exact pda_reaches_concat_input hfalseRun h0j'
          have hpjPhase : (ps ⟨j.val, by omega⟩).2 = q₁.2 := by
            have h1 := stamp_conf_phase_le M₀ k hprefixToJ
            have h2 := stamp_conf_phase_le M₀ k hjToEnd
            exact Fin.ext (by have := congrArg Fin.val htEq; omega)
          have hne_i := hne_m i
          have hne_j := hne_m j
          set Zi := (δs i.castSucc).head hne_i
          set tail_i := (δs i.castSucc).tail
          set tail_j := (δs j.castSucc).tail
          have hδi_eq : δs ⟨i.val, by omega⟩ = [Zi] ++ tail_i :=
            (List.cons_head_tail hne_i).symm
          have hδj_eq : δs ⟨j.val, by omega⟩ = [Zi] ++ tail_j := by
            have hcons := (List.cons_head_tail hne_j).symm
            change δs j.castSucc = [Zi] ++ tail_j
            rw [hcons, ← hheadEq]
            rfl
          rw [hδj_eq] at hjToEnd
          obtain ⟨topOut, _, _, hstripped⟩ := stamp_even_strip_bottom M₀ k hpjPhase
            (hpjPhase.trans htEq.symm ▸ heven) (by simp) hjToEnd
          have hshortcutSuffix : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨ps ⟨i.val, by omega⟩, List.replicate (N - j.val) true, δs ⟨i.val, by omega⟩⟩
              ⟨q₁, [], topOut ++ tail_i⟩ := by
            have hpij : ps ⟨i.val, by omega⟩ = ps ⟨j.val, by omega⟩ := hpEq
            rw [hpij, hδi_eq]
            exact PDA.Reaches.append_stack hstripped tail_i
          have h0i := checkpoints_segment hsteps 0 i.val (Nat.zero_le _) (by omega)
          rw [Nat.sub_zero] at h0i
          have h0i' : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨p₀, List.replicate i.val true, δ₀⟩
              ⟨ps ⟨i.val, by omega⟩, [], δs ⟨i.val, by omega⟩⟩ := by
            simpa [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, hp0, hδ0] using h0i
          have htrueShort : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨p₀, List.replicate (i.val + (N - j.val)) true, δ₀⟩
              ⟨q₁, [], topOut ++ tail_i⟩ := by
            rw [List.replicate_add]
            exact pda_reaches_concat_input h0i' hshortcutSuffix
          have hfullShort := pda_reaches_concat_input hfalseRun htrueShort
          have h2N : ∃ fTail,
              List.replicate (2 * N) false ++ List.replicate (i.val + (N - j.val)) true =
                false :: fTail := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * N ≠ 0)
            exact ⟨List.replicate m false ++ List.replicate (i.val + (N - j.val)) true,
              by simp [hm, List.replicate_succ]⟩
          obtain ⟨fTail, hfEq⟩ := h2N
          have hAccShort : (false :: fTail) ∈ quotientNumerator :=
            (hsync fTail).mp ⟨q₁, hq₁Fin, topOut ++ tail_i, hfEq ▸ hfullShort⟩
          rw [← hfEq] at hAccShort
          exact replicate_false_true_not_mem_of_lt hN (by omega) hAccShort
        · -- ODD PHASE: bounded stack height `≤ γ.length`, zero-pop pigeonhole on `true^N`!
          let Q := Q₀ × Fin (k + 1)
          let H := γ.length + 1
          let N := H * (Fintype.card Q * Fintype.card S) + 1
          have hN : 1 ≤ N := by dsimp [N]; omega
          obtain ⟨q₁, γ₁, hq₁Fin, hrun, htEq⟩ := hconst N hN
          obtain ⟨p₀, δ₀, hfalseRun, htrueRun⟩ := pda_reaches_split_input hrun
          obtain ⟨ps, δs, hp0, hδ0, hsteps, hlast⟩ := pda_replicate_checkpoints N htrueRun
          have hne_m : ∀ m : Fin N, δs m.castSucc ≠ [] :=
            checkpoint_stack_nonempty hsteps
          have hreach_m : ∀ m : Fin (N + 1),
              @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
                ⟨q, List.replicate (2 * N) false ++ List.replicate m.val true, γ⟩
                ⟨ps m, [], δs m⟩ ∧
              @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
                ⟨ps m, List.replicate (N - m.val) true, δs m⟩ ⟨q₁, [], γ₁⟩ := by
            intro m
            have h0m := checkpoints_segment hsteps 0 m.val (Nat.zero_le _) (Nat.le_of_lt_succ m.isLt)
            rw [Nat.sub_zero] at h0m
            have h0m' : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
                ⟨p₀, List.replicate m.val true, δ₀⟩ ⟨ps m, [], δs m⟩ := by
              simpa [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, hp0, hδ0] using h0m
            have hmN := checkpoints_segment hsteps m.val N (Nat.le_of_lt_succ m.isLt) le_rfl
            exact ⟨pda_reaches_concat_input hfalseRun h0m',
              by simpa only [List.append_nil] using pda_reaches_concat_input hmN hlast⟩
          have hphase_m : ∀ m : Fin (N + 1), (ps m).2 = q.2 := by
            intro m
            have h1 := stamp_conf_phase_le M₀ k (hreach_m m).1
            have h2 := stamp_conf_phase_le M₀ k (hreach_m m).2
            exact Fin.ext (by have := congrArg Fin.val htEq; omega)
          have hlen_m : ∀ m : Fin N, (δs m.castSucc).length < H := by
            intro m
            have hle := stamp_odd_stack_len_le M₀ k
              (hphase_m m.castSucc).symm hodd (hreach_m m.castSucc).1
            dsimp only at hle
            dsimp [H]
            omega
          have hcardLt : Fintype.card (Fin H × Q × S) < Fintype.card (Fin N) := by
            simp [Fintype.card_prod, Fintype.card_fin, N, Q, mul_assoc]
          obtain ⟨i, j, hijNe, htripleEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun m : Fin N =>
              ((⟨(δs m.castSucc).length, hlen_m m⟩ : Fin H),
                ps m.castSucc, (δs m.castSucc).head (hne_m m)))
            hcardLt
          wlog hijLt : i.val < j.val generalizing i j
          · exact this j i hijNe.symm htripleEq.symm (by omega)
          obtain ⟨hlenFinEq, hpAndHead⟩ := Prod.mk.inj htripleEq
          obtain ⟨hpEq, hheadEq⟩ := Prod.mk.inj hpAndHead
          have hlenEq : (δs j.castSucc).length = (δs i.castSucc).length :=
            (congrArg Fin.val hlenFinEq).symm
          have hseg_ij := checkpoints_segment hsteps i.val j.val (by omega) (by omega)
          have htailEq : (δs j.castSucc).tail = (δs i.castSucc).tail :=
            stamp_odd_same_len_eq_tail M₀ k
              ((hphase_m i.castSucc).trans (hphase_m j.castSucc).symm)
              ((hphase_m i.castSucc).symm ▸ hodd) hlenEq hseg_ij
          have hstkEq : δs i.castSucc = δs j.castSucc := by
            rw [← List.cons_head_tail (hne_m i),
              ← List.cons_head_tail (hne_m j), hheadEq, htailEq]
          have hshortcutSuffix : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨ps i.castSucc, List.replicate (N - j.val) true, δs i.castSucc⟩
              ⟨q₁, [], γ₁⟩ := by
            rw [hpEq, hstkEq]
            exact (hreach_m j.castSucc).2
          have hfullShort : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨q, (List.replicate (2 * N) false ++ List.replicate i.val true) ++
                List.replicate (N - j.val) true, γ⟩
              ⟨q₁, [], γ₁⟩ :=
            pda_reaches_concat_input (hreach_m i.castSucc).1 hshortcutSuffix
          have hfullShort' : @PDA.Reaches Q Bool S _ _ _ (M₀.stampTurns k).toPDA
              ⟨q, List.replicate (2 * N) false ++ List.replicate (i.val + (N - j.val)) true, γ⟩
              ⟨q₁, [], γ₁⟩ := by
            simpa [List.append_assoc, ← List.replicate_add] using hfullShort
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * N ≠ 0)
          let fTail := List.replicate m false ++ List.replicate (i.val + (N - j.val)) true
          have hfEq : List.replicate (2 * N) false ++ List.replicate (i.val + (N - j.val)) true =
              false :: fTail := by
            simp [fTail, hm, List.replicate_succ]
          have hAccShort : (false :: fTail) ∈ quotientNumerator :=
            (hsync fTail).mp ⟨q₁, hq₁Fin, γ₁, hfEq ▸ hfullShort'⟩
          rw [← hfEq] at hAccShort
          exact replicate_false_true_not_mem_of_lt hN (by omega) hAccShort

end StampPhaseLemmas

end FiniteTurnSeparation

/-! ## Main Separation Theorems (`quotientNumerator ∉ FiniteTurnDPDA`, `FiniteTurnDPDA ⊂ DCF`) -/

section Separation

/-- `quotientNumerator = {a^{2n} b^n | n ≥ 1}*` is not accepted by any `k`-turn DPDA for any
`k : ℕ`. -/
public theorem quotientNumerator_not_is_kTurnDPDA (k : ℕ) :
    ¬ is_kTurnDPDA k quotientNumerator := by
  intro hk
  rw [is_kTurnDPDA_iff_acceptsWithTurns] at hk
  obtain ⟨Q₀, S, hQ₀, hS, M₀, hAccTurns⟩ := hk
  let : Fintype Q₀ := hQ₀
  let : Fintype S := hS
  have hAccept : (M₀.stampTurns k).acceptsByFinalState = quotientNumerator :=
    (M₀.stampTurns_acceptsByFinalState k).trans hAccTurns
  have hnilMem : ([] : List Bool) ∈ (M₀.stampTurns k).acceptsByFinalState := by
    rw [hAccept]
    change ([] : List Bool) ∈ KStar.kstar quotientLeftBlock
    rw [Language.mem_kstar]
    exact ⟨[], rfl, by simp⟩
  obtain ⟨q₀, _, γ₀, hreach₀⟩ := hnilMem
  have hsync₀ := FiniteTurnSeparation.syncedAt_of_initial_eps M₀ k hAccept hreach₀
  exact FiniteTurnSeparation.no_syncedAt M₀ k (k - q₀.2.val) q₀ γ₀ rfl hsync₀

/-- `quotientNumerator` is not accepted by any finite-turn DPDA. -/
public theorem quotientNumerator_not_is_FiniteTurnDPDA :
    ¬ is_FiniteTurnDPDA quotientNumerator := by
  rintro ⟨k, hk⟩
  exact quotientNumerator_not_is_kTurnDPDA k hk

/-- Over `Bool`, finite-turn DPDAs form a strict subclass of `DCF`. -/
public theorem FiniteTurnDPDA_strict_subclass_DCF_bool :
    FiniteTurnDPDA.Class (T := Bool) ⊂ DCF := by
  refine ⟨FiniteTurnDPDA_subclass_DCF, ?_⟩
  intro hsub
  exact quotientNumerator_not_is_FiniteTurnDPDA (hsub DCFA2nBnPosStar.DCF_quotientNumerator)

/-- Over any nontrivial finite alphabet, `FiniteTurnDPDA.Class ⊂ DCF`. -/
public theorem FiniteTurnDPDA_strict_subclass_DCF {T : Type} [Fintype T] [Nontrivial T] :
    FiniteTurnDPDA.Class (T := T) ⊂ DCF := by
  refine ⟨FiniteTurnDPDA_subclass_DCF, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  let f : Bool → T := fun x => if x then b else a
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp [f] at hxy ⊢
    · exact False.elim (hab hxy)
    · exact False.elim (hab hxy.symm)
  have hDCF : is_DCF (Language.map f quotientNumerator) :=
    DCF_of_map_injective_DCF hf quotientNumerator DCFA2nBnPosStar.DCF_quotientNumerator
  have hFT : is_FiniteTurnDPDA (Language.map f quotientNumerator) := hsub hDCF
  exact quotientNumerator_not_is_FiniteTurnDPDA (is_FiniteTurnDPDA_of_map_injective hf hFT)

/-- Over any finite alphabet with at least `2` symbols, `FiniteTurnDPDA.Class ⊂ DCF`. -/
public theorem FiniteTurnDPDA_strict_subclass_DCF_of_card {T : Type} [Fintype T]
    (hT : 2 ≤ Fintype.card T) : FiniteTurnDPDA.Class (T := T) ⊂ DCF := by
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact FiniteTurnDPDA_strict_subclass_DCF

end Separation

end
