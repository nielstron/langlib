module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Equivalence.Binarize
public import Langlib.Automata.FiniteTurn.Equivalence.GrammarToPDA
public import Langlib.Classes.Ultralinear.Definition
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
@[expose]
public section

/-! # Turn-Stamped Binary PDAs to Linear and Ultralinear Grammars

Given any binary-push PDA `B : PDA Q T S` (`|δ| ≤ 2` on all transitions) and turn bound `k : ℕ`,
let `N := B.stampTurns k`. We construct a context-free grammar `grammarOfStampedBinaryPDA B k`
whose nonterminals are:
- `start` (rank `k`),
- `span q₀ t₀ Z q₁ t₁` (rank `t₁ - t₀`), representing runs `⟨(q₀, t₀), w, [Z]⟩ ↠ ⟨(q₁, t₁), [], []⟩`,
- `peelStay q' t₀ Y₁ t₁ Y₂ q_cur W_cur` (rank `t₁ - t₀`), peeling height-`1` stay steps of `Y₂`
  from the right when `Y₁` empties at the final odd phase `t₁`!

Key properties:
1. `grammar_language (grammarOfStampedBinaryPDA B k) = B.acceptsByEmptyStackWithTurns k`.
2. `grammar_ultralinear_rank k (grammarOfStampedBinaryPDA B k)` holds for every `k`.
3. When `k = 1`, `t₀ < t_mid < t₁` in `Fin 2` is vacuous, so the two-nonterminal split rules
   are empty and `grammar_linear (grammarOfStampedBinaryPDA B 1)` holds directly!
-/

open PDA Relation

section SymbolHelpers

variable {T : Type}

/-- Optional terminal as a symbol list of length `0` or `1`. -/
public def optTerm {N : Type} : Option T → List (symbol T N)
  | none => []
  | some a => [symbol.terminal a]

/-- Optional terminal as a terminal list of length `0` or `1`. -/
public def optList : Option T → List T
  | none => []
  | some a => [a]

@[simp]
public lemma optList_none : (optList none : List T) = [] := rfl

@[simp]
public lemma optList_some (a : T) : optList (some a) = [a] := rfl

@[simp]
public lemma optTerm_eq_map_optList {N : Type} (oa : Option T) :
    (optTerm oa : List (symbol T N)) = (optList oa).map symbol.terminal := by
  cases oa <;> rfl

private lemma linear_output_optTerm {N : Type} (oa : Option T) :
    linear_output (optTerm oa : List (symbol T N)) := by
  left
  intro x hx
  cases oa with
  | none => simp [optTerm] at hx
  | some a =>
      simp only [optTerm, List.mem_singleton] at hx
      exact ⟨a, hx⟩

private lemma linear_output_sandwich_opt {N : Type} (oa : Option T) (B_nt : N) (ob : Option T) :
    linear_output (optTerm oa ++ [symbol.nonterminal B_nt] ++ optTerm ob) :=
  Or.inr ⟨optList oa, B_nt, optList ob, by simp⟩

private lemma not_mem_optTerm_nt {N : Type} (oa : Option T) (X : N) :
    symbol.nonterminal X ∉ (optTerm oa : List (symbol T N)) := by
  cases oa <;> simp [optTerm]

private lemma deriv_one_rule {g : grammar T} {A : g.nt} {out : List (symbol T g.nt)}
    (hr : (⟨[], A, [], out⟩ : grule T g.nt) ∈ g.rules) :
    grammar_derives g [symbol.nonterminal A] out :=
  grammar_deri_of_tran ⟨⟨[], A, [], out⟩, hr, [], [], by simp, by simp⟩

private lemma cf_derivesIn_zero_eq {cfg : CF_grammar T} {u v : List (symbol T cfg.nt)}
    (h : CF_derivesIn cfg 0 u v) : u = v := by
  cases h
  rfl

private lemma cf_derivesIn_succ_head {cfg : CF_grammar T} :
    ∀ {n : ℕ} {u v : List (symbol T cfg.nt)},
      CF_derivesIn cfg (n + 1) u v →
      ∃ mid, CF_transforms cfg u mid ∧ CF_derivesIn cfg n mid v
  | 0, _, _, .tail h0 htr => by
      rw [cf_derivesIn_zero_eq h0]
      exact ⟨_, htr, .refl _⟩
  | _ + 1, _, _, .tail hprev htr => by
      obtain ⟨mid, hf, hm⟩ := cf_derivesIn_succ_head hprev
      exact ⟨mid, hf, hm.tail htr⟩

end SymbolHelpers

section PDAToGrammar

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Nonterminals of `grammarOfStampedBinaryPDA B k`. -/
public inductive StampedNT (Q S : Type) (k : ℕ) where
  | start
  | span (q₀ : Q) (t₀ : Fin (k + 1)) (Z : S) (q₁ : Q) (t₁ : Fin (k + 1))
  | peelStay (q' : Q) (t₀ : Fin (k + 1)) (Y₁ : S) (t₁ : Fin (k + 1))
      (Y₂ : S) (q_cur : Q) (W_cur : S)
deriving DecidableEq

/-- Unified single-transition predicate on `B.stampTurns k`. -/
public def stampedStep (B : PDA Q T S) (k : ℕ)
    (qt₀ : Q × Fin (k + 1)) (oa : Option T) (Z : S)
    (qt₁ : Q × Fin (k + 1)) (δ : List S) : Prop :=
  match oa with
  | some a => (qt₁, δ) ∈ (B.stampTurns k).transition_fun qt₀ a Z
  | none => (qt₁, δ) ∈ (B.stampTurns k).transition_fun' qt₀ Z

public lemma stampedStep_reaches₁ {B : PDA Q T S} {k : ℕ}
    {qt₀ qt₁ : Q × Fin (k + 1)} {oa : Option T} {Z : S} {δ : List S}
    (h : stampedStep B k qt₀ oa Z qt₁ δ) (rem : List T) (α : List S) :
    (B.stampTurns k).Reaches₁ ⟨qt₀, optList oa ++ rem, Z :: α⟩ ⟨qt₁, rem, δ ++ α⟩ := by
  cases oa with
  | some a =>
      exact Or.inl ⟨qt₁, δ, h, rfl⟩
  | none =>
      rcases rem with _ | ⟨b, rem'⟩
      · exact ⟨qt₁, δ, h, rfl⟩
      · exact Or.inr ⟨qt₁, δ, h, rfl⟩

public lemma reaches₁_to_stampedStep {B : PDA Q T S} {k : ℕ}
    {qt₀ : Q × Fin (k + 1)} {w : List T} {Z : S} {α : List S}
    {c₂ : conf (B.stampTurns k)}
    (h : (B.stampTurns k).Reaches₁ ⟨qt₀, w, Z :: α⟩ c₂) :
    ∃ (oa : Option T) (rem : List T) (qt₁ : Q × Fin (k + 1)) (δ : List S),
      w = optList oa ++ rem ∧ c₂ = ⟨qt₁, rem, δ ++ α⟩ ∧
      stampedStep B k qt₀ oa Z qt₁ δ := by
  rcases reaches₁_push h with ⟨a, y, qt₁, δ, rfl, rfl, ht⟩ | ⟨qt₁, δ, rfl, ht⟩
  · exact ⟨some a, y, qt₁, δ, rfl, rfl, ht⟩
  · exact ⟨none, w, qt₁, δ, rfl, rfl, ht⟩

/-- Predicate stating that every transition of `B` pushes at most `2` stack symbols. -/
public def IsBinaryPush (B : PDA Q T S) : Prop :=
  (∀ q a Z p δ, (p, δ) ∈ B.transition_fun q a Z → δ.length ≤ 2) ∧
  (∀ q Z p δ, (p, δ) ∈ B.transition_fun' q Z → δ.length ≤ 2)

public theorem binarizePDA_isBinaryPush (M : PDA Q T S) : IsBinaryPush (binarizePDA M) :=
  ⟨fun _ _ _ _ _ h => binarizePDA_trans_len_le M h,
   fun _ _ _ _ h => binarizePDA_eps_len_le M h⟩

public lemma stampedStep_properties {B : PDA Q T S} (hbin : IsBinaryPush B) {k : ℕ}
    {q₀ q₁ : Q} {t₀ t₁ : Fin (k + 1)} {oa : Option T} {Z : S} {δ : List S}
    (h : stampedStep B k (q₀, t₀) oa Z (q₁, t₁) δ) :
    δ.length ≤ 2 ∧ t₀.val ≤ t₁.val ∧
    (δ = [] → t₁ = t₀ ∧ t₀.val % 2 ≠ 0) ∧
    (δ.length = 2 → t₁ = t₀ ∧ t₀.val % 2 = 0) := by
  cases oa with
  | some a =>
      rcases h with ⟨hm, ht_eq, hall⟩
      dsimp only at hm ht_eq hall
      subst ht_eq
      refine ⟨hbin.1 q₀ a Z q₁ δ hm, le_rfl, ?_, ?_⟩
      · intro hnil
        subst hnil
        refine ⟨rfl, ?_⟩
        intro hev
        unfold allowedInPhase at hall
        simp [hev] at hall
      · intro h2
        refine ⟨rfl, ?_⟩
        by_contra hodd
        unfold allowedInPhase at hall
        simp [hodd, h2] at hall
  | none =>
      rcases h with ⟨hm, ht_eq, hall⟩ | hinc
      · dsimp only at hm ht_eq hall
        subst ht_eq
        refine ⟨hbin.2 q₀ Z q₁ δ hm, le_rfl, ?_, ?_⟩
        · intro hnil
          subst hnil
          refine ⟨rfl, ?_⟩
          intro hev
          unfold allowedInPhase at hall
          simp [hev] at hall
        · intro h2
          refine ⟨rfl, ?_⟩
          by_contra hodd
          unfold allowedInPhase at hall
          simp [hodd, h2] at hall
      · split_ifs at hinc with hlt
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hinc
          rcases hinc with ⟨⟨rfl, rfl⟩, rfl⟩
          refine ⟨by simp, ?_, by simp, by simp⟩
          change t₀.val ≤ t₀.val + 1
          omega
        · exact False.elim hinc

/-! ## Grammar Construction -/

open Classical in
/-- Rule families of `grammarOfStampedBinaryPDA B k`. -/
public noncomputable def stampedInitRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ : Finset (Q × Fin (k + 1))).toList.map fun ⟨qf, t₁⟩ =>
    ⟨[], .start, [],
      [symbol.nonterminal (.span B.initial_state ⟨0, Nat.zero_lt_succ k⟩ B.start_symbol qf t₁)]⟩

open Classical in
public noncomputable def stampedPopRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ : Finset (Q × Fin (k + 1) × Option T × S × Q)).toList.filterMap
    fun ⟨q₀, t₀, oa, Z, q₁⟩ =>
      if stampedStep B k (q₀, t₀) oa Z (q₁, t₀) [] then
        some ⟨[], .span q₀ t₀ Z q₁ t₀, [], optTerm oa⟩
      else none

open Classical in
public noncomputable def stampedStayRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ :
      Finset (Q × Fin (k + 1) × Option T × S × Q × Fin (k + 1) × S × Q × Fin (k + 1))).toList.filterMap
    fun ⟨q₀, t₀, oa, Z, q', t', W, q₁, t₁⟩ =>
      if t₀.val ≤ t'.val ∧ t'.val ≤ t₁.val ∧ stampedStep B k (q₀, t₀) oa Z (q', t') [W] then
        some ⟨[], .span q₀ t₀ Z q₁ t₁, [],
          optTerm oa ++ [symbol.nonterminal (.span q' t' W q₁ t₁)]⟩
      else none

open Classical in
public noncomputable def stampedPushPeelRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ :
      Finset (Q × Fin (k + 1) × Option T × S × Q × S × S × Q × Option T × S × Q × Fin (k + 1))).toList.filterMap
    fun ⟨q₀, t₀, oa, Z, q', Y₁, Y₂, q_pop, ob, W_last, q₁, t₁⟩ =>
      if t₀.val < t₁.val ∧
         stampedStep B k (q₀, t₀) oa Z (q', t₀) [Y₁, Y₂] ∧
         stampedStep B k (q_pop, t₁) ob W_last (q₁, t₁) [] then
        some ⟨[], .span q₀ t₀ Z q₁ t₁, [],
          optTerm oa ++
            [symbol.nonterminal (.peelStay q' t₀ Y₁ t₁ Y₂ q_pop W_last)] ++
            optTerm ob⟩
      else none

open Classical in
public noncomputable def stampedPeelBaseRules (_B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ :
      Finset (Q × Fin (k + 1) × S × Fin (k + 1) × S × Q)).toList.map
    fun ⟨q', t₀, Y₁, t₁, Y₂, r₁⟩ =>
      ⟨[], .peelStay q' t₀ Y₁ t₁ Y₂ r₁ Y₂, [],
        [symbol.nonterminal (.span q' t₀ Y₁ r₁ t₁)]⟩

open Classical in
public noncomputable def stampedPeelStepRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ :
      Finset (Q × Fin (k + 1) × S × Fin (k + 1) × S × Q × S × Option T × Q × S)).toList.filterMap
    fun ⟨q', t₀, Y₁, t₁, Y₂, q_prev, W_prev, oc, q_cur, W_cur⟩ =>
      if stampedStep B k (q_prev, t₁) oc W_prev (q_cur, t₁) [W_cur] then
        some ⟨[], .peelStay q' t₀ Y₁ t₁ Y₂ q_cur W_cur, [],
          [symbol.nonterminal (.peelStay q' t₀ Y₁ t₁ Y₂ q_prev W_prev)] ++ optTerm oc⟩
      else none

open Classical in
public noncomputable def stampedPushSplitRules (B : PDA Q T S) (k : ℕ) :
    List (grule T (StampedNT Q S k)) :=
  (Finset.univ :
      Finset (Q × Fin (k + 1) × Option T × S × Q × S × S × Q × Fin (k + 1) × Q × Fin (k + 1))).toList.filterMap
    fun ⟨q₀, t₀, oa, Z, q', Y₁, Y₂, r₁, t_mid, q₁, t₁⟩ =>
      if t₀.val < t_mid.val ∧ t_mid.val < t₁.val ∧
         stampedStep B k (q₀, t₀) oa Z (q', t₀) [Y₁, Y₂] then
        some ⟨[], .span q₀ t₀ Z q₁ t₁, [],
          optTerm oa ++
            [symbol.nonterminal (.span q' t₀ Y₁ r₁ t_mid),
             symbol.nonterminal (.span r₁ t_mid Y₂ q₁ t₁)]⟩
      else none

/-- The ultralinear (and for `k = 1`, linear) grammar equivalent to `B.stampTurns k`. -/
@[reducible]
public noncomputable def grammarOfStampedBinaryPDA (B : PDA Q T S) (k : ℕ) : grammar T where
  nt := StampedNT Q S k
  initial := .start
  rules :=
    stampedInitRules B k ++
    stampedPopRules B k ++
    stampedStayRules B k ++
    stampedPushPeelRules B k ++
    stampedPeelBaseRules B k ++
    stampedPeelStepRules B k ++
    stampedPushSplitRules B k

private lemma mem_stampedRules_iff {B : PDA Q T S} {k : ℕ}
    {r : grule T (StampedNT Q S k)} :
    r ∈ (grammarOfStampedBinaryPDA B k).rules ↔
      r ∈ stampedInitRules B k ∨
      r ∈ stampedPopRules B k ∨
      r ∈ stampedStayRules B k ∨
      r ∈ stampedPushPeelRules B k ∨
      r ∈ stampedPeelBaseRules B k ∨
      r ∈ stampedPeelStepRules B k ∨
      r ∈ stampedPushSplitRules B k := by
  simp [grammarOfStampedBinaryPDA, List.mem_append]

/-! ## Rank-`k` Ultralinearity and `k = 1` Linearity -/

/-- Rank assignment on `StampedNT Q S k` witnessing `grammar_ultralinear_rank k`. -/
public def stampedNTRank {k : ℕ} : StampedNT Q S k → Fin (k + 1)
  | .start => ⟨k, Nat.lt_succ_self k⟩
  | .span _ t₀ _ _ t₁ => ⟨t₁.val - t₀.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t₁.isLt⟩
  | .peelStay _ t₀ _ t₁ _ _ _ => ⟨t₁.val - t₀.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t₁.isLt⟩

/-- `grammarOfStampedBinaryPDA B k` is context-free and ultralinear of rank `k`. -/
public theorem grammarOfStampedBinaryPDA_ultralinear_rank (B : PDA Q T S) (k : ℕ) :
    grammar_ultralinear_rank k (grammarOfStampedBinaryPDA B k) := by
  classical
  have hcf_and_rank : ∀ r ∈ (grammarOfStampedBinaryPDA B k).rules,
      (r.input_L = [] ∧ r.input_R = []) ∧
      ((linear_output r.output_string ∧
        ∀ X, symbol.nonterminal X ∈ r.output_string →
          stampedNTRank X ≤ stampedNTRank r.input_N) ∨
       (∀ X, symbol.nonterminal X ∈ r.output_string →
          stampedNTRank X < stampedNTRank r.input_N)) := by
    intro r hr
    rcases mem_stampedRules_iff.mp hr with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · -- `stampedInitRules`
      simp only [stampedInitRules, List.mem_map] at h1
      obtain ⟨⟨qf, t₁⟩, -, rfl⟩ := h1
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨Or.inr ⟨[], _, [], rfl⟩, ?_⟩⟩
      intro X hX
      simp only [List.mem_singleton, symbol.nonterminal.injEq] at hX
      subst hX
      show t₁.val - 0 ≤ k
      have := t₁.isLt; omega
    · -- `stampedPopRules`
      simp only [stampedPopRules, List.mem_filterMap] at h2
      obtain ⟨⟨q₀, t₀, oa, Z, q₁⟩, -, hif⟩ := h2
      split_ifs at hif with hst
      simp only [Option.some.injEq] at hif
      subst hif
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨linear_output_optTerm oa, ?_⟩⟩
      intro X hX
      exact False.elim (not_mem_optTerm_nt oa X hX)
    · -- `stampedStayRules`
      simp only [stampedStayRules, List.mem_filterMap] at h3
      obtain ⟨⟨q₀, t₀, oa, Z, q', t', W, q₁, t₁⟩, -, hif⟩ := h3
      dsimp only at hif
      split_ifs at hif with hc
      simp only [Option.some.injEq] at hif
      subst hif
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · simpa using linear_output_sandwich_opt oa (StampedNT.span q' t' W q₁ t₁) none
      · intro X hX
        simp only [List.mem_append, List.mem_singleton] at hX
        rcases hX with hX | hX
        · exact False.elim (not_mem_optTerm_nt oa X hX)
        · injection hX with hX_eq
          subst hX_eq
          show t₁.val - t'.val ≤ t₁.val - t₀.val
          omega
    · -- `stampedPushPeelRules`
      simp only [stampedPushPeelRules, List.mem_filterMap] at h4
      obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, q_pop, ob, W_last, q₁, t₁⟩, -, hif⟩ := h4
      dsimp only at hif
      split_ifs at hif with hc
      simp only [Option.some.injEq] at hif
      subst hif
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨linear_output_sandwich_opt oa _ ob, ?_⟩⟩
      intro X hX
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with (hX | hX) | hX
      · exact False.elim (not_mem_optTerm_nt oa X hX)
      · injection hX with hX_eq
        subst hX_eq
        exact le_rfl
      · exact False.elim (not_mem_optTerm_nt ob X hX)
    · -- `stampedPeelBaseRules`
      simp only [stampedPeelBaseRules, List.mem_map] at h5
      obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, r₁⟩, -, rfl⟩ := h5
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨Or.inr ⟨[], _, [], rfl⟩, ?_⟩⟩
      intro X hX
      simp only [List.mem_singleton, symbol.nonterminal.injEq] at hX
      subst hX
      exact le_rfl
    · -- `stampedPeelStepRules`
      simp only [stampedPeelStepRules, List.mem_filterMap] at h6
      obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, q_prev, W_prev, oc, q_cur, W_cur⟩, -, hif⟩ := h6
      dsimp only at hif
      split_ifs at hif with hc
      simp only [Option.some.injEq] at hif
      subst hif
      refine ⟨⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · simpa using
          linear_output_sandwich_opt none (StampedNT.peelStay q' t₀ Y₁ t₁ Y₂ q_prev W_prev) oc
      · intro X hX
        simp only [List.mem_append, List.mem_singleton] at hX
        rcases hX with hX | hX
        · injection hX with hX_eq
          subst hX_eq
          exact le_rfl
        · exact False.elim (not_mem_optTerm_nt oc X hX)
    · -- `stampedPushSplitRules`
      simp only [stampedPushSplitRules, List.mem_filterMap] at h7
      obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, r₁, t_mid, q₁, t₁⟩, -, hif⟩ := h7
      dsimp only at hif
      split_ifs at hif with hc
      simp only [Option.some.injEq] at hif
      subst hif
      refine ⟨⟨rfl, rfl⟩, Or.inr ?_⟩
      intro X hX
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with hX | (hX | hX)
      · exact False.elim (not_mem_optTerm_nt oa X hX)
      · injection hX with hX_eq
        subst hX_eq
        show t_mid.val - t₀.val < t₁.val - t₀.val
        omega
      · injection hX with hX_eq
        subst hX_eq
        show t₁.val - t_mid.val < t₁.val - t₀.val
        omega
  exact ⟨fun r hr => (hcf_and_rank r hr).1, stampedNTRank, fun r hr => (hcf_and_rank r hr).2⟩

/-- When `k = 1`, `stampedPushSplitRules B 1` is empty, so `grammarOfStampedBinaryPDA B 1` is
purely **linear** (`grammar_linear`). -/
public theorem grammarOfStampedBinaryPDA_one_linear (B : PDA Q T S) :
    grammar_linear (grammarOfStampedBinaryPDA B 1) := by
  classical
  intro r hr
  rcases mem_stampedRules_iff.mp hr with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp only [stampedInitRules, List.mem_map] at h1
    obtain ⟨⟨qf, t₁⟩, -, rfl⟩ := h1
    exact ⟨rfl, rfl, Or.inr ⟨[], _, [], rfl⟩⟩
  · simp only [stampedPopRules, List.mem_filterMap] at h2
    obtain ⟨⟨q₀, t₀, oa, Z, q₁⟩, -, hif⟩ := h2
    dsimp only at hif
    split_ifs at hif
    simp only [Option.some.injEq] at hif; subst hif
    exact ⟨rfl, rfl, linear_output_optTerm oa⟩
  · simp only [stampedStayRules, List.mem_filterMap] at h3
    obtain ⟨⟨q₀, t₀, oa, Z, q', t', W, q₁, t₁⟩, -, hif⟩ := h3
    dsimp only at hif
    split_ifs at hif
    simp only [Option.some.injEq] at hif; subst hif
    exact ⟨rfl, rfl,
      by simpa using linear_output_sandwich_opt oa (StampedNT.span q' t' W q₁ t₁) none⟩
  · simp only [stampedPushPeelRules, List.mem_filterMap] at h4
    obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, q_pop, ob, W_last, q₁, t₁⟩, -, hif⟩ := h4
    dsimp only at hif
    split_ifs at hif
    simp only [Option.some.injEq] at hif; subst hif
    exact ⟨rfl, rfl, linear_output_sandwich_opt oa _ ob⟩
  · simp only [stampedPeelBaseRules, List.mem_map] at h5
    obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, r₁⟩, -, rfl⟩ := h5
    exact ⟨rfl, rfl, Or.inr ⟨[], _, [], rfl⟩⟩
  · simp only [stampedPeelStepRules, List.mem_filterMap] at h6
    obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, q_prev, W_prev, oc, q_cur, W_cur⟩, -, hif⟩ := h6
    dsimp only at hif
    split_ifs at hif
    simp only [Option.some.injEq] at hif; subst hif
    exact ⟨rfl, rfl,
      by simpa using
        linear_output_sandwich_opt none (StampedNT.peelStay q' t₀ Y₁ t₁ Y₂ q_prev W_prev) oc⟩
  · simp only [stampedPushSplitRules, List.mem_filterMap] at h7
    obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, r₁, t_mid, q₁, t₁⟩, -, hif⟩ := h7
    dsimp only at hif
    split_ifs at hif with hc
    exfalso
    have ht₁ := t₁.isLt
    omega

/-! ## Soundness (`grammar_language → acceptsByEmptyStackWithTurns`) -/

/-- Semantic interpretation of each nonterminal of `grammarOfStampedBinaryPDA B k`. -/
public def stampedNTMeaning (B : PDA Q T S) (k : ℕ) : StampedNT Q S k → List T → Prop
  | .start, w => w ∈ (B.stampTurns k).acceptsByEmptyStack
  | .span q₀ t₀ Z q₁ t₁, w =>
      (B.stampTurns k).Reaches ⟨(q₀, t₀), w, [Z]⟩ ⟨(q₁, t₁), [], []⟩
  | .peelStay q' t₀ Y₁ t₁ Y₂ q_cur W_cur, w =>
      ∃ (r₁ : Q) (u₁ u_stay : List T),
        w = u₁ ++ u_stay ∧
        (B.stampTurns k).Reaches ⟨(q', t₀), u₁, [Y₁]⟩ ⟨(r₁, t₁), [], []⟩ ∧
        (B.stampTurns k).Reaches ⟨(r₁, t₁), u_stay, [Y₂]⟩ ⟨(q_cur, t₁), [], [W_cur]⟩

private lemma reaches_prepend_stampedStep {B : PDA Q T S} {k : ℕ}
    {qt₀ qt₁ qt₂ : Q × Fin (k + 1)} {oa : Option T} {w' : List T} {Z : S}
    {δ γ_end : List S}
    (hstep : stampedStep B k qt₀ oa Z qt₁ δ)
    (hrest : (B.stampTurns k).Reaches ⟨qt₁, w', δ⟩ ⟨qt₂, [], γ_end⟩) :
    (B.stampTurns k).Reaches ⟨qt₀, optList oa ++ w', [Z]⟩ ⟨qt₂, [], γ_end⟩ :=
  Relation.ReflTransGen.head (by simpa using stampedStep_reaches₁ hstep w' []) hrest

private lemma reaches_append_input_stack {B : PDA Q T S} {k : ℕ}
    {qt₀ qt₁ : Q × Fin (k + 1)} {u₁ u₂ : List T} {α β γ : List S}
    (h : (B.stampTurns k).Reaches ⟨qt₀, u₁, α⟩ ⟨qt₁, [], β⟩) :
    (B.stampTurns k).Reaches ⟨qt₀, u₁ ++ u₂, α ++ γ⟩ ⟨qt₁, u₂, β ++ γ⟩ := by
  have h1 := h.append_stack γ
  exact (unconsumed_input u₂).mp h1

private lemma stampedGrammar_sound_derivesIn (B : PDA Q T S) (k : ℕ) :
    ∀ (n : ℕ) (X : StampedNT Q S k) (w : List T),
      CF_derivesIn
        (cfg_of_grammar (grammarOfStampedBinaryPDA B k)
          (grammarOfStampedBinaryPDA_ultralinear_rank B k).1)
        n [symbol.nonterminal X] (w.map symbol.terminal) →
      stampedNTMeaning B k X w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro X w hder
      rcases n with _ | n'
      · exfalso
        have heq := cf_derivesIn_zero_eq hder
        cases w <;> simp at heq
      · -- Unpack first step
        obtain ⟨mid, hfirst, hrest⟩ := cf_derivesIn_succ_head hder
        unfold CF_transforms cfg_of_grammar at hfirst
        dsimp only at hfirst
        rcases hfirst with ⟨r_cf, c, d, hr_cf, hbef, rfl⟩
        have hcd : c = [] ∧ r_cf.1 = X ∧ d = [] := by
          have h1 : ([symbol.nonterminal X] : List (symbol T (StampedNT Q S k))) =
              List.map symbol.terminal ([] : List T) ++ [symbol.nonterminal X] ++
                List.map symbol.terminal ([] : List T) := by simp
          rw [h1] at hbef
          obtain ⟨hc, hrX, hd⟩ :=
            eq_of_terminal_sandwich (g := grammarOfStampedBinaryPDA B k) hbef
          exact ⟨by simpa using hc, hrX, by simpa using hd⟩
        rcases hcd with ⟨rfl, rfl, rfl⟩
        simp only [List.nil_append, List.append_nil] at hrest
        obtain ⟨gr, hgr_mem, hgr_eq⟩ := List.mem_map.mp hr_cf
        have hX_eq : gr.input_N = r_cf.1 := congrArg Prod.fst hgr_eq
        have hout_eq : gr.output_string = r_cf.2 := congrArg Prod.snd hgr_eq
        rw [← hX_eq]
        rw [← hout_eq] at hrest
        rcases mem_stampedRules_iff.mp hgr_mem with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · -- `stampedInitRules`
          simp only [stampedInitRules, List.mem_map] at h1
          obtain ⟨⟨qf, t₁⟩, -, rfl⟩ := h1
          have hspan := ih n' (Nat.lt_succ_self n') _ w hrest
          exact ⟨(qf, t₁), hspan⟩
        · -- `stampedPopRules`
          simp only [stampedPopRules, List.mem_filterMap] at h2
          obtain ⟨⟨q₀, t₀, oa, Z, q₁⟩, -, hif⟩ := h2
          dsimp only at hif
          split_ifs at hif with hst
          simp only [Option.some.injEq] at hif; subst hif
          rw [optTerm_eq_map_optList] at hrest
          obtain ⟨_, heq_w⟩ := cf_derivesIn_terminals_eq hrest
          have hinj : Function.Injective (symbol.terminal (T := T) (N := StampedNT Q S k)) :=
            fun _ _ hab => by cases hab; rfl
          have hw : w = optList oa := hinj.list_map heq_w
          subst hw
          dsimp only [stampedNTMeaning]
          simpa using Relation.ReflTransGen.single (stampedStep_reaches₁ hst [] [])
        · -- `stampedStayRules`
          simp only [stampedStayRules, List.mem_filterMap] at h3
          obtain ⟨⟨q₀, t₀, oa, Z, q', t', W, q₁, t₁⟩, -, hif⟩ := h3
          dsimp only at hif
          split_ifs at hif with hc
          simp only [Option.some.injEq] at hif; subst hif
          rw [optTerm_eq_map_optList] at hrest
          have hrest' : CF_derivesIn
              (cfg_of_grammar (grammarOfStampedBinaryPDA B k)
                (grammarOfStampedBinaryPDA_ultralinear_rank B k).1) n'
              ((optList oa).map symbol.terminal ++
                [symbol.nonterminal (.span q' t' W q₁ t₁)] ++
                ([] : List T).map symbol.terminal)
              (w.map symbol.terminal) := by
            rw [List.map_nil, List.append_nil]
            exact hrest
          obtain ⟨m, hw_eq, hm_der⟩ := cf_derivesIn_sandwich_inv hrest'
          rw [List.append_nil] at hw_eq
          subst hw_eq
          have hsub := ih n' (Nat.lt_succ_self n') _ m hm_der
          exact reaches_prepend_stampedStep hc.2.2 hsub
        · -- `stampedPushPeelRules`
          simp only [stampedPushPeelRules, List.mem_filterMap] at h4
          obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, q_pop, ob, W_last, q₁, t₁⟩, -, hif⟩ := h4
          dsimp only at hif
          split_ifs at hif with hc
          simp only [Option.some.injEq] at hif; subst hif
          rw [optTerm_eq_map_optList, optTerm_eq_map_optList] at hrest
          obtain ⟨m, hw_eq, hm_der⟩ := cf_derivesIn_sandwich_inv hrest
          subst hw_eq
          obtain ⟨r₁, u₁, u_stay, rfl, hr_Y₁, hr_stay⟩ :=
            ih n' (Nat.lt_succ_self n') _ m hm_der
          have hpop_last : (B.stampTurns k).Reaches
              ⟨(q_pop, t₁), optList ob, [W_last]⟩ ⟨(q₁, t₁), [], []⟩ :=
            Relation.ReflTransGen.single (by simpa using stampedStep_reaches₁ hc.2.2 [] [])
          have hr_Y₂ : (B.stampTurns k).Reaches
              ⟨(r₁, t₁), u_stay ++ optList ob, [Y₂]⟩ ⟨(q₁, t₁), [], []⟩ := by
            have h1 := (unconsumed_input (optList ob)).mp hr_stay
            simpa [conf.appendInput] using h1.trans hpop_last
          have hr_Y₁_ctx : (B.stampTurns k).Reaches
              ⟨(q', t₀), u₁ ++ (u_stay ++ optList ob), [Y₁, Y₂]⟩
              ⟨(r₁, t₁), u_stay ++ optList ob, [Y₂]⟩ :=
            reaches_append_input_stack (γ := [Y₂]) hr_Y₁
          have hcomb := hr_Y₁_ctx.trans hr_Y₂
          dsimp only [stampedNTMeaning]
          simpa [List.append_assoc] using reaches_prepend_stampedStep hc.2.1 hcomb
        · -- `stampedPeelBaseRules`
          simp only [stampedPeelBaseRules, List.mem_map] at h5
          obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, r₁⟩, -, rfl⟩ := h5
          have hsub := ih n' (Nat.lt_succ_self n') _ w hrest
          exact ⟨r₁, w, [], by simp, hsub, Relation.ReflTransGen.refl⟩
        · -- `stampedPeelStepRules`
          simp only [stampedPeelStepRules, List.mem_filterMap] at h6
          obtain ⟨⟨q', t₀, Y₁, t₁, Y₂, q_prev, W_prev, oc, q_cur, W_cur⟩, -, hif⟩ := h6
          dsimp only at hif
          split_ifs at hif with hc
          simp only [Option.some.injEq] at hif; subst hif
          rw [optTerm_eq_map_optList] at hrest
          have hrest' : CF_derivesIn
              (cfg_of_grammar (grammarOfStampedBinaryPDA B k)
                (grammarOfStampedBinaryPDA_ultralinear_rank B k).1) n'
              (([] : List T).map symbol.terminal ++
                [symbol.nonterminal (.peelStay q' t₀ Y₁ t₁ Y₂ q_prev W_prev)] ++
                (optList oc).map symbol.terminal)
              (w.map symbol.terminal) := by
            rw [List.map_nil, List.nil_append]
            exact hrest
          obtain ⟨m, hw_eq, hm_der⟩ := cf_derivesIn_sandwich_inv hrest'
          simp only [List.nil_append] at hw_eq
          subst hw_eq
          obtain ⟨r₁, u₁, u_stay, rfl, hr_Y₁, hr_stay⟩ :=
            ih n' (Nat.lt_succ_self n') _ m hm_der
          have hstep_c : (B.stampTurns k).Reaches
              ⟨(q_prev, t₁), optList oc, [W_prev]⟩ ⟨(q_cur, t₁), [], [W_cur]⟩ :=
            Relation.ReflTransGen.single (by simpa using stampedStep_reaches₁ hc [] [])
          have hr_stay' : (B.stampTurns k).Reaches
              ⟨(r₁, t₁), u_stay ++ optList oc, [Y₂]⟩ ⟨(q_cur, t₁), [], [W_cur]⟩ := by
            have h1 := (unconsumed_input (optList oc)).mp hr_stay
            simpa [conf.appendInput] using h1.trans hstep_c
          exact ⟨r₁, u₁, u_stay ++ optList oc, by simp [List.append_assoc], hr_Y₁, hr_stay'⟩
        · -- `stampedPushSplitRules`
          simp only [stampedPushSplitRules, List.mem_filterMap] at h7
          obtain ⟨⟨q₀, t₀, oa, Z, q', Y₁, Y₂, r₁, t_mid, q₁, t₁⟩, -, hif⟩ := h7
          dsimp only at hif
          split_ifs at hif with hc
          simp only [Option.some.injEq] at hif; subst hif
          rw [optTerm_eq_map_optList] at hrest
          obtain ⟨zs_a, zs_rest, na, n_rest, hsum1, hweq1, hda, hd_rest⟩ :=
            cf_derivesIn_append_inv hrest
          obtain ⟨rfl, rfl⟩ := cf_derivesIn_terminals_eq hda
          obtain ⟨wa, w_rest, rfl, hwa_eq, hw_rest_eq⟩ := map_terminal_eq_append_inv hweq1
          have hinj : Function.Injective (symbol.terminal (T := T) (N := StampedNT Q S k)) :=
            fun _ _ hab => by cases hab; rfl
          have hwa : wa = optList oa := hinj.list_map hwa_eq.symm
          subst hwa
          have hd_rest' : CF_derivesIn
              (cfg_of_grammar (grammarOfStampedBinaryPDA B k)
                (grammarOfStampedBinaryPDA_ultralinear_rank B k).1) n_rest
              ([symbol.nonterminal (.span q' t₀ Y₁ r₁ t_mid)] ++
               [symbol.nonterminal (.span r₁ t_mid Y₂ q₁ t₁)])
              (w_rest.map symbol.terminal) := hw_rest_eq ▸ hd_rest
          obtain ⟨zs₁, zs₂, n₁, n₂, hsum2, hweq2, hd₁, hd₂⟩ :=
            cf_derivesIn_append_inv hd_rest'
          obtain ⟨u₁, u₂, rfl, hzs₁, hzs₂⟩ := map_terminal_eq_append_inv hweq2
          have hr₁ := ih n₁ (by omega) _ u₁ (hzs₁ ▸ hd₁)
          have hr₂ := ih n₂ (by omega) _ u₂ (hzs₂ ▸ hd₂)
          have hr₁_ctx : (B.stampTurns k).Reaches
              ⟨(q', t₀), u₁ ++ u₂, [Y₁, Y₂]⟩ ⟨(r₁, t_mid), u₂, [Y₂]⟩ :=
            reaches_append_input_stack (γ := [Y₂]) hr₁
          exact reaches_prepend_stampedStep hc.2.2 (hr₁_ctx.trans hr₂)

/-! ## Completeness (`acceptsByEmptyStackWithTurns → grammar_language`) -/

/-- Any non-empty empty-stack run in `B.stampTurns k` ends at an **odd** phase index. -/
private lemma stamped_emptyStack_end_odd {B : PDA Q T S} (hbin : IsBinaryPush B) {k m : ℕ}
    {q₀ q₁ : Q} {t₀ t₁ : Fin (k + 1)} {w : List T} {Z : S} {α : List S}
    (h : (B.stampTurns k).ReachesIn m ⟨(q₀, t₀), w, Z :: α⟩ ⟨(q₁, t₁), [], []⟩) :
    t₁.val % 2 ≠ 0 := by
  rcases m with _ | m'
  · have heq := reachesIn_zero h
    injection heq with _ _ hstk
    cases hstk
  · obtain ⟨c_pen, _, hlast⟩ := reachesIn_iff_split_last.mpr h
    rw [← reaches₁_iff_reachesIn_one] at hlast
    rcases c_pen with ⟨⟨qp, tp⟩, wp, _ | ⟨Zp, αp⟩⟩
    · simp [Reaches₁, step] at hlast
    · obtain ⟨oa, rem, qt₁', δ, _, hc_eq, hst⟩ := reaches₁_to_stampedStep hlast
      injection hc_eq with hqt _ hstk_nil
      subst hqt
      have hδ_nil : δ = [] := (List.append_eq_nil_iff.mp hstk_nil.symm).1
      obtain ⟨_, _, hpop, _⟩ := stampedStep_properties hbin hst
      obtain ⟨rfl, hodd⟩ := hpop hδ_nil
      exact hodd

/-- In an odd phase `t₁`, a height-preserving (`[Y₂] ↠ [W_cur]`) run in `B.stampTurns k`
derives `peelStay` whenever `span` derives `u₁`. -/
private lemma peelStay_derives_of_stayRun {B : PDA Q T S} {k : ℕ}
    {q' r₁ : Q} {t₀ t₁ : Fin (k + 1)} (ht₁_odd : t₁.val % 2 ≠ 0)
    {Y₁ Y₂ : S} {u₁ : List T}
    (hspan_Y₁ : grammar_derives (grammarOfStampedBinaryPDA B k)
      [symbol.nonterminal (.span q' t₀ Y₁ r₁ t₁)] (u₁.map symbol.terminal)) :
    ∀ {m : ℕ} {q_cur : Q} {W_cur : S} {u_stay : List T},
      (B.stampTurns k).ReachesIn m ⟨(r₁, t₁), u_stay, [Y₂]⟩ ⟨(q_cur, t₁), [], [W_cur]⟩ →
      grammar_derives (grammarOfStampedBinaryPDA B k)
        [symbol.nonterminal (.peelStay q' t₀ Y₁ t₁ Y₂ q_cur W_cur)]
        ((u₁ ++ u_stay).map symbol.terminal) := by
  classical
  intro m
  induction m with
  | zero =>
      intro q_cur W_cur u_stay hr0
      have heq := reachesIn_zero hr0
      injection heq with hqt hu hstk
      injection hqt with hq _
      have hw_eq : Y₂ = W_cur := List.head_eq_of_cons_eq hstk
      subst hq hu hw_eq
      have hbase_mem : (⟨[], .peelStay q' t₀ Y₁ t₁ Y₂ r₁ Y₂, [],
          [symbol.nonterminal (.span q' t₀ Y₁ r₁ t₁)]⟩ :
            grule T (StampedNT Q S k)) ∈
          (grammarOfStampedBinaryPDA B k).rules := by
        refine mem_stampedRules_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        simp only [stampedPeelBaseRules, List.mem_map]
        exact ⟨(q', t₀, Y₁, t₁, Y₂, r₁), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      simpa using grammar_deri_of_deri_deri (deriv_one_rule hbase_mem) hspan_Y₁
  | succ m ih =>
      intro q_cur W_cur u_stay hr_succ
      obtain ⟨c_prev, hr_prev, hlast1⟩ := reachesIn_iff_split_last.mpr hr_succ
      rw [← reaches₁_iff_reachesIn_one] at hlast1
      have hreach_prev : (B.stampTurns k).Reaches ⟨(r₁, t₁), u_stay, [Y₂]⟩ c_prev :=
        reaches_of_reachesIn hr_prev
      have hreach_post : (B.stampTurns k).Reaches c_prev ⟨(q_cur, t₁), [], [W_cur]⟩ :=
        Relation.ReflTransGen.single hlast1
      obtain ⟨hle1, hsyn1, _⟩ := stampTurns_reaches_to_withTurns hreach_prev
      obtain ⟨hle2, _, _⟩ := stampTurns_reaches_to_withTurns hreach_post
      rcases c_prev with ⟨⟨q_prev, t_prev⟩, w_prev, stk_prev⟩
      have ht_prev : t_prev = t₁ := Fin.ext (by dsimp at hle1 hle2; omega)
      subst t_prev
      -- Stack height of `c_prev`: cannot be `[]` (since `hlast1` fires) and `≤ 1` since `t₁` odd!
      have hlen_le1 : stk_prev.length ≤ 1 := by
        have hsub0 : t₁.val - t₁.val = 0 := Nat.sub_self _
        have hdec_f : decide (t₁.val % 2 = 0) = false := decide_eq_false ht₁_odd
        dsimp at hsyn1
        rw [hsub0, hdec_f] at hsyn1
        simpa using reachesWithTurns_zero_false_length_le hsyn1
      rcases stk_prev with _ | ⟨W_prev, α_prev⟩
      · simp [Reaches₁, step] at hlast1
      · have hα_nil : α_prev = [] := by simp at hlen_le1; exact hlen_le1
        subst hα_nil
        obtain ⟨oc, rem_c, qt_end, δ_c, hw_prev_eq, hc_end_eq, hst_c⟩ :=
          reaches₁_to_stampedStep hlast1
        injection hc_end_eq with hqt_end hrem_nil hδ_eq
        subst hqt_end hrem_nil
        simp only [List.append_nil] at hw_prev_eq hδ_eq
        subst hw_prev_eq hδ_eq
        obtain ⟨u_pref, hu_stay_eq⟩ := decreasing_input hreach_prev
        dsimp only at hu_stay_eq
        have hr_prev' : (B.stampTurns k).ReachesIn m
            ⟨(r₁, t₁), u_pref, [Y₂]⟩ ⟨(q_prev, t₁), [], [W_prev]⟩ :=
          (unconsumed_input_N (optList oc)).mpr (by
            dsimp only [conf.appendInput]
            rw [List.nil_append, ← hu_stay_eq]
            exact hr_prev)
        have hih := ih hr_prev'
        have hstep_rule : (⟨[], .peelStay q' t₀ Y₁ t₁ Y₂ q_cur W_cur, [],
            [symbol.nonterminal (.peelStay q' t₀ Y₁ t₁ Y₂ q_prev W_prev)] ++ optTerm oc⟩ :
              grule T (StampedNT Q S k)) ∈
            (grammarOfStampedBinaryPDA B k).rules := by
          refine mem_stampedRules_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
          simp only [stampedPeelStepRules, List.mem_filterMap]
          refine ⟨(q', t₀, Y₁, t₁, Y₂, q_prev, W_prev, oc, q_cur, W_cur),
            Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
          simp [hst_c]
        have hd1 := deriv_one_rule hstep_rule
        have hd2 := grammar_deri_with_postfix (optTerm oc) hih
        have htot := grammar_deri_of_deri_deri hd1 hd2
        rw [hu_stay_eq]
        simpa [List.map_append, List.append_assoc] using htot

/-- Main completeness lemma: every `n`-step empty-stack run of `B.stampTurns k` from `[Z]` is
derived by `.span q₀ t₀ Z q₁ t₁`. -/
public theorem stampedSpan_derives_of_reachesIn {B : PDA Q T S} (hbin : IsBinaryPush B) (k : ℕ) :
    ∀ (n : ℕ) {q₀ q₁ : Q} {t₀ t₁ : Fin (k + 1)} {Z : S} {w : List T},
      (B.stampTurns k).ReachesIn n ⟨(q₀, t₀), w, [Z]⟩ ⟨(q₁, t₁), [], []⟩ →
      grammar_derives (grammarOfStampedBinaryPDA B k)
        [symbol.nonterminal (.span q₀ t₀ Z q₁ t₁)] (w.map symbol.terminal) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro q₀ q₁ t₀ t₁ Z w hrun
      rcases n with _ | n'
      · have heq := reachesIn_zero hrun
        injection heq with _ _ hstk
        cases hstk
      · obtain ⟨c_mid, hfirst1, hrest_n⟩ := reachesIn_iff_split_first.mpr hrun
        rw [← reaches₁_iff_reachesIn_one] at hfirst1
        obtain ⟨oa, w', ⟨q', t'⟩, δ, rfl, rfl, hst⟩ := reaches₁_to_stampedStep hfirst1
        simp only [List.append_nil] at hrest_n
        obtain ⟨hδ_len, ht₀_le_t', hδ_nil_prop, hδ_two_prop⟩ :=
          stampedStep_properties hbin hst
        rcases δ with _ | ⟨Y₁, _ | ⟨Y₂, _ | _⟩⟩
        · -- `δ = []`: pop in 1 step
          obtain ⟨ht'_eq, _⟩ := hδ_nil_prop rfl
          subst t'
          obtain ⟨hw'_eq, _, hqt_eq⟩ := reaches_on_empty_stack (reaches_of_reachesIn hrest_n)
          injection hqt_eq with hq_eq ht_eq
          subst hw'_eq q₁ t₁
          have hpop_mem : (⟨[], .span q₀ t₀ Z q' t₀, [], optTerm oa⟩ :
              grule T (StampedNT Q S k)) ∈
              (grammarOfStampedBinaryPDA B k).rules := by
            refine mem_stampedRules_iff.mpr (Or.inr (Or.inl ?_))
            simp only [stampedPopRules, List.mem_filterMap]
            exact ⟨(q₀, t₀, oa, Z, q'), Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hst]⟩
          simpa using deriv_one_rule hpop_mem
        · -- `δ = [Y₁]`: height-1 stay/turn step
          have ht'_le_t₁ : t'.val ≤ t₁.val :=
            (stampTurns_reaches_to_withTurns (reaches_of_reachesIn hrest_n)).1
          have hsub := ih n' (Nat.lt_succ_self n') hrest_n
          have hstay_mem : (⟨[], .span q₀ t₀ Z q₁ t₁, [],
              optTerm oa ++ [symbol.nonterminal (.span q' t' Y₁ q₁ t₁)]⟩ :
                grule T (StampedNT Q S k)) ∈
              (grammarOfStampedBinaryPDA B k).rules := by
            refine mem_stampedRules_iff.mpr (Or.inr (Or.inr (Or.inl ?_)))
            simp only [stampedStayRules, List.mem_filterMap]
            refine ⟨(q₀, t₀, oa, Z, q', t', Y₁, q₁, t₁),
              Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
            simp [ht₀_le_t', ht'_le_t₁, hst]
          have hd1 := deriv_one_rule hstay_mem
          have hd2 := grammar_deri_with_prefix (optTerm oa) hsub
          simpa [List.map_append] using grammar_deri_of_deri_deri hd1 hd2
        · -- `δ = [Y₁, Y₂]`: binary push
          obtain ⟨ht'_eq, ht₀_even⟩ := hδ_two_prop rfl
          subst t'
          have hrest_split : (B.stampTurns k).ReachesIn n'
              ⟨(q', t₀), w', [Y₁] ++ [Y₂]⟩ ⟨(q₁, t₁), [], []⟩ := hrest_n
          obtain ⟨⟨r₁, t_mid⟩, m₁, m₂, u₁, u₂, rfl, hm₁, hm₂, hr₁, hr₂⟩ :=
            split_stack hrest_split
          have ht₀_le_mid : t₀.val ≤ t_mid.val :=
            (stampTurns_reaches_to_withTurns (reaches_of_reachesIn hr₁)).1
          have ht_mid_odd : t_mid.val % 2 ≠ 0 := stamped_emptyStack_end_odd hbin hr₁
          have ht₀_lt_mid : t₀.val < t_mid.val := by omega
          have ht_mid_le_t₁ : t_mid.val ≤ t₁.val :=
            (stampTurns_reaches_to_withTurns (reaches_of_reachesIn hr₂)).1
          have hder₁ := ih m₁ (Nat.lt_succ_of_le hm₁) hr₁
          by_cases hlt_mid : t_mid.val < t₁.val
          · -- `t₀ < t_mid < t₁`: Clause-2 split rule!
            have hder₂ := ih m₂ (Nat.lt_succ_of_le hm₂) hr₂
            have hsplit_mem : (⟨[], .span q₀ t₀ Z q₁ t₁, [],
                optTerm oa ++
                  [symbol.nonterminal (.span q' t₀ Y₁ r₁ t_mid),
                   symbol.nonterminal (.span r₁ t_mid Y₂ q₁ t₁)]⟩ :
                  grule T (StampedNT Q S k)) ∈
                (grammarOfStampedBinaryPDA B k).rules := by
              refine mem_stampedRules_iff.mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
              simp only [stampedPushSplitRules, List.mem_filterMap]
              refine ⟨(q₀, t₀, oa, Z, q', Y₁, Y₂, r₁, t_mid, q₁, t₁),
                Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
              simp [ht₀_lt_mid, hlt_mid, hst]
            have hd1 := deriv_one_rule hsplit_mem
            have hd_pair : grammar_derives (grammarOfStampedBinaryPDA B k)
                ([symbol.nonterminal (.span q' t₀ Y₁ r₁ t_mid)] ++
                 [symbol.nonterminal (.span r₁ t_mid Y₂ q₁ t₁)])
                (u₁.map symbol.terminal ++ u₂.map symbol.terminal) :=
              (grammar_deri_with_postfix _ hder₁).trans
                (grammar_deri_with_prefix _ hder₂)
            have hd_rhs := grammar_deri_with_prefix (optTerm oa) hd_pair
            simpa [List.map_append, List.append_assoc] using
              grammar_deri_of_deri_deri hd1 hd_rhs
          · -- `t_mid = t₁` (`t₁` odd): right-peeling `peelStay` rules!
            have ht_eq : t_mid = t₁ := Fin.ext (by omega)
            subst t₁
            rcases m₂ with _ | m_stay
            · have heq := reachesIn_zero hr₂
              injection heq with _ _ hstk
              cases hstk
            · obtain ⟨c_pop, hr_stay_full, hpop1⟩ := reachesIn_iff_split_last.mpr hr₂
              rw [← reaches₁_iff_reachesIn_one] at hpop1
              have hreach_stay : (B.stampTurns k).Reaches ⟨(r₁, t_mid), u₂, [Y₂]⟩ c_pop :=
                reaches_of_reachesIn hr_stay_full
              obtain ⟨hle_a, _, _⟩ := stampTurns_reaches_to_withTurns hreach_stay
              obtain ⟨hle_b, _, _⟩ :=
                stampTurns_reaches_to_withTurns (Relation.ReflTransGen.single hpop1)
              rcases c_pop with ⟨⟨q_pop, t_pop⟩, w_pop, stk_pop⟩
              have ht_pop : t_pop = t_mid := Fin.ext (by dsimp at hle_a hle_b; omega)
              subst t_pop
              rcases stk_pop with _ | ⟨W_last, α_pop⟩
              · simp [Reaches₁, step] at hpop1
              · obtain ⟨ob, rem_b, qt_f, δ_b, hw_pop_eq, hcf_eq, hst_pop⟩ :=
                  reaches₁_to_stampedStep hpop1
                injection hcf_eq with hqtf hremb_nil hδb_nil
                subst hqtf hremb_nil
                obtain ⟨hδb_empty, hα_pop_empty⟩ := List.append_eq_nil_iff.mp hδb_nil.symm
                subst hδb_empty hα_pop_empty
                simp only [List.append_nil] at hw_pop_eq
                subst hw_pop_eq
                obtain ⟨u_stay, hu₂_eq⟩ := decreasing_input hreach_stay
                dsimp only at hu₂_eq
                have hr_stay : (B.stampTurns k).ReachesIn m_stay
                    ⟨(r₁, t_mid), u_stay, [Y₂]⟩ ⟨(q_pop, t_mid), [], [W_last]⟩ :=
                  (unconsumed_input_N (optList ob)).mpr (by
                    dsimp only [conf.appendInput]
                    rw [List.nil_append, ← hu₂_eq]
                    exact hr_stay_full)
                have hpeel_der := peelStay_derives_of_stayRun ht_mid_odd hder₁ hr_stay
                have hpush_peel_mem : (⟨[], .span q₀ t₀ Z q₁ t_mid, [],
                    optTerm oa ++
                      [symbol.nonterminal (.peelStay q' t₀ Y₁ t_mid Y₂ q_pop W_last)] ++
                      optTerm ob⟩ :
                      grule T (StampedNT Q S k)) ∈
                    (grammarOfStampedBinaryPDA B k).rules := by
                  refine mem_stampedRules_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
                  simp only [stampedPushPeelRules, List.mem_filterMap]
                  refine ⟨(q₀, t₀, oa, Z, q', Y₁, Y₂, q_pop, ob, W_last, q₁, t_mid),
                    Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
                  simp [ht₀_lt_mid, hst, hst_pop]
                have hd1 := deriv_one_rule hpush_peel_mem
                have hd2 := grammar_deri_with_postfix (optTerm ob)
                  (grammar_deri_with_prefix (optTerm oa) hpeel_der)
                rw [hu₂_eq]
                simpa [List.map_append, List.append_assoc] using
                  grammar_deri_of_deri_deri hd1 hd2
        · simp at hδ_len

/-- Language equivalence: `grammarOfStampedBinaryPDA B k` generates precisely
`B.acceptsByEmptyStackWithTurns k` whenever `IsBinaryPush B`. -/
public theorem grammarOfStampedBinaryPDA_language {B : PDA Q T S} (hbin : IsBinaryPush B)
    (k : ℕ) :
    grammar_language (grammarOfStampedBinaryPDA B k) = B.acceptsByEmptyStackWithTurns k := by
  rw [← stampTurns_acceptsByEmptyStack B k]
  let G := grammarOfStampedBinaryPDA B k
  let hcf := (grammarOfStampedBinaryPDA_ultralinear_rank B k).1
  ext w
  constructor
  · intro hw
    have hcf_der : CF_derives (cfg_of_grammar G hcf)
        [symbol.nonterminal .start] (w.map symbol.terminal) :=
      (cfg_of_grammar_derives_iff G hcf _ _).mpr hw
    obtain ⟨n, hderIn⟩ := CF_derivesIn_of_derives hcf_der
    exact stampedGrammar_sound_derivesIn B k n .start w hderIn
  · rintro ⟨⟨qf, t₁⟩, hreach⟩
    rw [reaches_iff_reachesIn] at hreach
    obtain ⟨n, hrun⟩ := hreach
    have hspan := stampedSpan_derives_of_reachesIn hbin k n hrun
    have hinit_mem : (⟨[], .start, [],
        [symbol.nonterminal
          (.span B.initial_state ⟨0, Nat.zero_lt_succ k⟩ B.start_symbol qf t₁)]⟩ :
          grule T (StampedNT Q S k)) ∈ G.rules := by
      refine mem_stampedRules_iff.mpr (Or.inl ?_)
      simp only [stampedInitRules, List.mem_map]
      exact ⟨(qf, t₁), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    exact grammar_deri_of_deri_deri (deriv_one_rule hinit_mem) hspan

/-! ## Consequences for `1`-Turn and `k`-Turn PDAs -/

/-- Every `1`-turn PDA language is linear. -/
public theorem is_Linear_of_is_kTurnPDA_one {L : Language T}
    (hL : is_kTurnPDA 1 L) : is_Linear L := by
  have hes : is_kTurnPDA_emptyStack 1 L := is_kTurnPDA_emptyStack_one_iff.mpr hL
  obtain ⟨Q₀, S₀, _, _, M, rfl⟩ := hes
  let B := binarizePDA M
  refine ⟨grammarOfStampedBinaryPDA B 1,
    grammarOfStampedBinaryPDA_one_linear B, ?_⟩
  rw [grammarOfStampedBinaryPDA_language (binarizePDA_isBinaryPush M) 1,
      binarizePDA_acceptsByEmptyStackWithTurns]

/-- Every `k`-turn PDA language is ultralinear. -/
public theorem is_Ultralinear_of_is_kTurnPDA {k : ℕ} {L : Language T}
    (hL : is_kTurnPDA k L) : is_Ultralinear L := by
  have hes := is_kTurnPDA_imp_emptyStack_succ hL
  set k' := if k % 2 = 1 then k else k + 1
  obtain ⟨Q₀, S₀, _, _, M, rfl⟩ := hes
  let B := binarizePDA M
  refine ⟨grammarOfStampedBinaryPDA B k',
    ⟨k', grammarOfStampedBinaryPDA_ultralinear_rank B k'⟩, ?_⟩
  rw [grammarOfStampedBinaryPDA_language (binarizePDA_isBinaryPush M) k',
      binarizePDA_acceptsByEmptyStackWithTurns]

end PDAToGrammar

end
