module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Definition
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Lattice
@[expose]
public section

/-! # Stack-Push Binarization for Finite-Turn PDAs

Given any `M : PDA Q T S`, `binarizePDA M` replaces every multi-symbol push
`Z ↦ [Y₁, …, Yₘ]` (`m ≥ 3`) with an initial binary push `[Yₘ₋₁, Yₘ]` followed by
`m - 2` deterministic ε-pushes `[Yᵢ, Yᵢ₊₁]` of length `2`.

Every transition `(q', δ)` of `binarizePDA M` satisfies `δ.length ≤ 2`, and
`(binarizePDA M).acceptsByEmptyStackWithTurns k = M.acceptsByEmptyStackWithTurns k`
for all `k : ℕ`.
-/

namespace PDA

section Binarize

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Set of all `(targetState, pushList)` pairs occurring in `M`. -/
public def allTransPairs (M : PDA Q T S) : Set (Q × List S) :=
  (⋃ (q : Q) (a : T) (Z : S), M.transition_fun q a Z) ∪
  (⋃ (q : Q) (Z : S), M.transition_fun' q Z)

public lemma allTransPairs_finite (M : PDA Q T S) : (allTransPairs M).Finite := by
  refine (Set.finite_iUnion fun q => Set.finite_iUnion fun a =>
    Set.finite_iUnion fun Z => M.finite q a Z).union
    (Set.finite_iUnion fun q => Set.finite_iUnion fun Z => M.finite' q Z)

/-- Finite set of `(targetState, remainingReversePushSuffix)` queues needed during
multi-symbol pushes. -/
public def pushQueueSet (M : PDA Q T S) : Set (Q × List S) :=
  ⋃ pβ ∈ allTransPairs M, ⋃ i : Fin pβ.2.length, {(pβ.1, pβ.2.reverse.drop i.val)}

public lemma pushQueueSet_finite (M : PDA Q T S) : (pushQueueSet M).Finite :=
  Set.Finite.biUnion (allTransPairs_finite M) fun _ _ =>
    Set.finite_iUnion fun _ => Set.toFinite _

/-- Subtype of valid intermediate push queues. -/
public abbrev PushQueue (M : PDA Q T S) : Type :=
  { qys : Q × List S // qys ∈ pushQueueSet M }

noncomputable instance (M : PDA Q T S) : Fintype (PushQueue M) :=
  (pushQueueSet_finite M).fintype

/-- State space of `binarizePDA M`: normal states `Sum.inl q` and deterministic
pushing queues `Sum.inr qys`. -/
public abbrev BinarizeState (M : PDA Q T S) : Type :=
  Q ⊕ PushQueue M

public lemma mem_pushQueueSet_drop2 {M : PDA Q T S} {p : Q} {β : List S}
    (hpβ : (p, β) ∈ allTransPairs M) {z₀ z₁ y : S} {ys : List S}
    (hrev : β.reverse = z₀ :: z₁ :: y :: ys) :
    (p, y :: ys) ∈ pushQueueSet M := by
  have hlen : 2 < β.length := by
    have := congrArg List.length hrev
    simp at this
    omega
  refine Set.mem_biUnion hpβ (Set.mem_iUnion.mpr ⟨⟨2, hlen⟩, ?_⟩)
  simp [hrev]

public lemma mem_pushQueueSet_tail {M : PDA Q T S} {p : Q} {y y' : S} {ys' : List S}
    (hmem : (p, y :: y' :: ys') ∈ pushQueueSet M) :
    (p, y' :: ys') ∈ pushQueueSet M := by
  simp only [pushQueueSet, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
  rcases hmem with ⟨⟨p₀, β⟩, hpβ, ⟨i, hi⟩, rfl, hdrop⟩
  have hlen_drop : (β.reverse.drop i).length = (y :: y' :: ys').length :=
    congrArg List.length hdrop.symm
  simp only [List.length_drop, List.length_reverse, List.length_cons] at hlen_drop
  have hi' : i + 1 < β.length := by omega
  refine ⟨(p, β), hpβ, ⟨i + 1, hi'⟩, rfl, ?_⟩
  have h1 : β.reverse.drop (i + 1) = (β.reverse.drop i).drop 1 := by
    rw [List.drop_drop, Nat.add_comm]
  rw [h1, ← hdrop]
  rfl

open Classical in
/-- Construct a `PushQueue` state when `(p, ys) ∈ pushQueueSet M` (non-dependently). -/
public noncomputable def mkQueueState (M : PDA Q T S) (p : Q) (ys : List S) :
    BinarizeState M :=
  if h : (p, ys) ∈ pushQueueSet M then Sum.inr ⟨(p, ys), h⟩ else Sum.inl p

public lemma mkQueueState_of_mem {M : PDA Q T S} {p : Q} {ys : List S}
    (h : (p, ys) ∈ pushQueueSet M) :
    mkQueueState M p ys = Sum.inr ⟨(p, ys), h⟩ := by
  unfold mkQueueState
  exact dif_pos h

/-- Encode one `(p, β)` transition from `M` into its first binarized transition `(s', δ)`
with `δ.length ≤ 2`. -/
public noncomputable def encodeFirstPush (M : PDA Q T S) (p : Q) (β : List S) :
    BinarizeState M × List S :=
  match β.reverse with
  | [] => (Sum.inl p, [])
  | [z₀] => (Sum.inl p, [z₀])
  | [z₀, z₁] => (Sum.inl p, [z₁, z₀])
  | z₀ :: z₁ :: y :: ys => (mkQueueState M p (y :: ys), [z₁, z₀])

public lemma encodeFirstPush_of_reverse_nil (M : PDA Q T S) (p : Q) {β : List S}
    (h : β.reverse = []) : encodeFirstPush M p β = (Sum.inl p, []) := by
  unfold encodeFirstPush; rw [h]

public lemma encodeFirstPush_of_reverse_singleton (M : PDA Q T S) (p : Q) {β : List S} {z₀ : S}
    (h : β.reverse = [z₀]) : encodeFirstPush M p β = (Sum.inl p, [z₀]) := by
  unfold encodeFirstPush; rw [h]

public lemma encodeFirstPush_of_reverse_pair (M : PDA Q T S) (p : Q) {β : List S} {z₀ z₁ : S}
    (h : β.reverse = [z₀, z₁]) : encodeFirstPush M p β = (Sum.inl p, [z₁, z₀]) := by
  unfold encodeFirstPush; rw [h]

public lemma encodeFirstPush_of_reverse_cons3 {M : PDA Q T S} {p : Q} {β : List S}
    (hpβ : (p, β) ∈ allTransPairs M) {z₀ z₁ y : S} {ys : List S}
    (h : β.reverse = z₀ :: z₁ :: y :: ys) :
    encodeFirstPush M p β =
      (Sum.inr ⟨(p, y :: ys), mem_pushQueueSet_drop2 hpβ h⟩, [z₁, z₀]) := by
  unfold encodeFirstPush
  rw [h]
  dsimp only
  rw [mkQueueState_of_mem (mem_pushQueueSet_drop2 hpβ h)]

public lemma encodeFirstPush_length_le (M : PDA Q T S) (p : Q) (β : List S) :
    (encodeFirstPush M p β).2.length ≤ 2 := by
  unfold encodeFirstPush
  split <;> simp

/-- Deterministic ε-step for `PushQueue M` states. -/
public noncomputable def binarizeQueueEps (M : PDA Q T S) (qys : PushQueue M) (X : S) :
    Set (BinarizeState M × List S) :=
  match qys.1.2 with
  | [] => ∅
  | [y] => {(Sum.inl qys.1.1, [y, X])}
  | y :: y' :: ys' => {(mkQueueState M qys.1.1 (y' :: ys'), [y, X])}

/-- Input-reading transitions for `binarizePDA M`. -/
public noncomputable def binarizeTrans (M : PDA Q T S) :
    BinarizeState M → T → S → Set (BinarizeState M × List S)
  | Sum.inl q, a, Z =>
      (fun pβ : Q × List S => encodeFirstPush M pβ.1 pβ.2) '' M.transition_fun q a Z
  | Sum.inr _, _, _ => ∅

/-- ε-transitions for `binarizePDA M`. -/
public noncomputable def binarizeEps (M : PDA Q T S) :
    BinarizeState M → S → Set (BinarizeState M × List S)
  | Sum.inl q, Z =>
      (fun pβ : Q × List S => encodeFirstPush M pβ.1 pβ.2) '' M.transition_fun' q Z
  | Sum.inr qys, X => binarizeQueueEps M qys X

/-- The stack-push binarized PDA associated to `M`. -/
public noncomputable def binarizePDA (M : PDA Q T S) : PDA (BinarizeState M) T S where
  initial_state := Sum.inl M.initial_state
  start_symbol := M.start_symbol
  final_states := { s | ∃ q ∈ M.final_states, s = Sum.inl q }
  transition_fun := binarizeTrans M
  transition_fun' := binarizeEps M
  finite s a Z := by
    cases s with
    | inl q => exact (M.finite q a Z).image _
    | inr _ => dsimp [binarizeTrans]; exact Set.toFinite _
  finite' s Z := by
    cases s with
    | inl q => exact (M.finite' q Z).image _
    | inr qys =>
        dsimp [binarizeEps, binarizeQueueEps]
        split <;> exact Set.toFinite _

/-- Every input-reading transition of `binarizePDA M` pushes at most `2` stack symbols. -/
public theorem binarizePDA_trans_len_le (M : PDA Q T S)
    {s s' : BinarizeState M} {a : T} {Z : S} {δ : List S}
    (h : (s', δ) ∈ (binarizePDA M).transition_fun s a Z) :
    δ.length ≤ 2 := by
  cases s with
  | inl q =>
      obtain ⟨⟨p, β⟩, _, heq⟩ := h
      dsimp only at heq
      have hlen := encodeFirstPush_length_le M p β
      rw [heq] at hlen
      exact hlen
  | inr _ => exact False.elim h

/-- Every ε-transition of `binarizePDA M` pushes at most `2` stack symbols. -/
public theorem binarizePDA_eps_len_le (M : PDA Q T S)
    {s s' : BinarizeState M} {Z : S} {δ : List S}
    (h : (s', δ) ∈ (binarizePDA M).transition_fun' s Z) :
    δ.length ≤ 2 := by
  cases s with
  | inl q =>
      obtain ⟨⟨p, β⟩, _, heq⟩ := h
      dsimp only at heq
      have hlen := encodeFirstPush_length_le M p β
      rw [heq] at hlen
      exact hlen
  | inr qys =>
      change (s', δ) ∈ binarizeQueueEps M qys Z at h
      unfold binarizeQueueEps at h
      split at h
      · exact False.elim h
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; simp
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; simp

/-- Lift a configuration of `M` into `binarizePDA M`. -/
public def liftBinConf (M : PDA Q T S) (c : conf M) : conf (binarizePDA M) :=
  ⟨Sum.inl c.state, c.input, c.stack⟩

private lemma eq_of_reverse_eq {α : Type*} {l r : List α} (h : l.reverse = r) :
    l = r.reverse := by
  rw [← h, List.reverse_reverse]

/-- Forward execution of a non-empty queue `(p, y :: ys)` is a `0`-turn `up` run arriving at
`⟨Sum.inl p, w, (y :: ys).reverse ++ X :: rest⟩`. -/
private lemma runQueue_forward (M : PDA Q T S) (p : Q) (y : S) (ys : List S)
    (hq : (p, y :: ys) ∈ pushQueueSet M) (w : List T) (X : S) (rest : List S) :
    (binarizePDA M).ReachesWithTurns 0 true
      ⟨Sum.inr ⟨(p, y :: ys), hq⟩, w, X :: rest⟩
      ⟨Sum.inl p, w, (y :: ys).reverse ++ X :: rest⟩ := by
  induction ys generalizing y X rest with
  | nil =>
      have hstep : (binarizePDA M).Reaches₁
          ⟨Sum.inr ⟨(p, [y]), hq⟩, w, X :: rest⟩
          ⟨Sum.inl p, w, y :: X :: rest⟩ := by
        rcases w with _ | ⟨a, w'⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, binarizeQueueEps]
          exact ⟨Sum.inl p, [y, X], Set.mem_singleton _, rfl⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, binarizeQueueEps]
          exact Or.inr ⟨Sum.inl p, [y, X], Set.mem_singleton _, rfl⟩
      exact .step_up (c₂ := ⟨Sum.inl p, w, y :: X :: rest⟩) (by simp) hstep .refl
  | cons y' ys' ih =>
      have hq' := mem_pushQueueSet_tail hq
      have hmk : mkQueueState M p (y' :: ys') = Sum.inr ⟨(p, y' :: ys'), hq'⟩ :=
        mkQueueState_of_mem hq'
      have hstep : (binarizePDA M).Reaches₁
          ⟨Sum.inr ⟨(p, y :: y' :: ys'), hq⟩, w, X :: rest⟩
          ⟨Sum.inr ⟨(p, y' :: ys'), hq'⟩, w, y :: X :: rest⟩ := by
        rcases w with _ | ⟨a, w'⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, binarizeQueueEps]
          exact ⟨Sum.inr ⟨(p, y' :: ys'), hq'⟩, [y, X], by simp [hmk], rfl⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, binarizeQueueEps]
          exact Or.inr ⟨Sum.inr ⟨(p, y' :: ys'), hq'⟩, [y, X], by simp [hmk], rfl⟩
      have hrest := ih y' hq' y (X :: rest)
      have heq : (y' :: ys').reverse ++ y :: X :: rest =
          (y :: y' :: ys').reverse ++ X :: rest := by
        simp [List.append_assoc]
      rw [heq] at hrest
      exact .step_up (c₂ := ⟨Sum.inr ⟨(p, y' :: ys'), hq'⟩, w, y :: X :: rest⟩)
        (by simp) hstep hrest

/-- Forward simulation of a single `up` step of `M` in `binarizePDA M` (0 turns). -/
private lemma binarize_step_up_forward (M : PDA Q T S) {c₁ c₂ : conf M}
    (hlen : c₁.stack.length ≤ c₂.stack.length) (hstep : M.Reaches₁ c₁ c₂) :
    (binarizePDA M).ReachesWithTurns 0 true (liftBinConf M c₁) (liftBinConf M c₂) := by
  rcases c₁ with ⟨q, w₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at hstep
  · rcases reaches₁_push hstep with ⟨a, y_in, p, β, rfl, rfl, ht⟩ | ⟨p, β, rfl, ht⟩
    · have hpβ : (p, β) ∈ allTransPairs M :=
        Or.inl (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Z, ht⟩⟩⟩)
      have h1 : (binarizePDA M).Reaches₁
          (liftBinConf M ⟨q, a :: y_in, Z :: α⟩)
          ⟨(encodeFirstPush M p β).1, y_in, (encodeFirstPush M p β).2 ++ α⟩ := by
        simp only [Reaches₁, step, binarizePDA, binarizeTrans, liftBinConf]
        exact Or.inl ⟨(encodeFirstPush M p β).1, (encodeFirstPush M p β).2,
          ⟨(p, β), ht, rfl⟩, rfl⟩
      rcases hrev : β.reverse with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨y₀, ys⟩⟩⟩
      · have hβ : β = [] := eq_of_reverse_eq hrev
        subst hβ; simp at hlen
      · rw [encodeFirstPush_of_reverse_singleton M p hrev] at h1
        have hβ : β = [z₀] := eq_of_reverse_eq hrev
        subst hβ
        exact .step_up (c₂ := ⟨Sum.inl p, y_in, [z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 .refl
      · rw [encodeFirstPush_of_reverse_pair M p hrev] at h1
        have hβ : β = [z₁, z₀] := eq_of_reverse_eq hrev
        subst hβ
        exact .step_up (c₂ := ⟨Sum.inl p, y_in, [z₁, z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 .refl
      · rw [encodeFirstPush_of_reverse_cons3 hpβ hrev] at h1
        have hq_mem := mem_pushQueueSet_drop2 hpβ hrev
        have hq_run := runQueue_forward M p y₀ ys hq_mem y_in z₁ (z₀ :: α)
        have hβ_eq : (y₀ :: ys).reverse ++ z₁ :: z₀ :: α = β ++ α := by
          have hβ := eq_of_reverse_eq hrev
          rw [hβ]; simp [List.append_assoc]
        rw [hβ_eq] at hq_run
        exact .step_up (c₂ := ⟨Sum.inr ⟨(p, y₀ :: ys), hq_mem⟩, y_in, [z₁, z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 hq_run
    · have hpβ : (p, β) ∈ allTransPairs M :=
        Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨Z, ht⟩⟩)
      have h1 : (binarizePDA M).Reaches₁
          (liftBinConf M ⟨q, w₁, Z :: α⟩)
          ⟨(encodeFirstPush M p β).1, w₁, (encodeFirstPush M p β).2 ++ α⟩ := by
        rcases w₁ with _ | ⟨a, y_in⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, liftBinConf]
          exact ⟨(encodeFirstPush M p β).1, (encodeFirstPush M p β).2,
            ⟨(p, β), ht, rfl⟩, rfl⟩
        · simp only [Reaches₁, step, binarizePDA, binarizeEps, liftBinConf]
          exact Or.inr ⟨(encodeFirstPush M p β).1, (encodeFirstPush M p β).2,
            ⟨(p, β), ht, rfl⟩, rfl⟩
      rcases hrev : β.reverse with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨y₀, ys⟩⟩⟩
      · have hβ : β = [] := eq_of_reverse_eq hrev
        subst hβ; simp at hlen
      · rw [encodeFirstPush_of_reverse_singleton M p hrev] at h1
        have hβ : β = [z₀] := eq_of_reverse_eq hrev
        subst hβ
        exact .step_up (c₂ := ⟨Sum.inl p, w₁, [z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 .refl
      · rw [encodeFirstPush_of_reverse_pair M p hrev] at h1
        have hβ : β = [z₁, z₀] := eq_of_reverse_eq hrev
        subst hβ
        exact .step_up (c₂ := ⟨Sum.inl p, w₁, [z₁, z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 .refl
      · rw [encodeFirstPush_of_reverse_cons3 hpβ hrev] at h1
        have hq_mem := mem_pushQueueSet_drop2 hpβ hrev
        have hq_run := runQueue_forward M p y₀ ys hq_mem w₁ z₁ (z₀ :: α)
        have hβ_eq : (y₀ :: ys).reverse ++ z₁ :: z₀ :: α = β ++ α := by
          have hβ := eq_of_reverse_eq hrev
          rw [hβ]; simp [List.append_assoc]
        rw [hβ_eq] at hq_run
        exact .step_up (c₂ := ⟨Sum.inr ⟨(p, y₀ :: ys), hq_mem⟩, w₁, [z₁, z₀] ++ α⟩)
          (by simp [liftBinConf]) h1 hq_run

private lemma encodeFirstPush_of_len_le_one (M : PDA Q T S) (p : Q) {β : List S}
    (hβ : β.length ≤ 1) : encodeFirstPush M p β = (Sum.inl p, β) := by
  rcases β with _ | ⟨z₀, _ | ⟨z₁, rest⟩⟩
  · rfl
  · rfl
  · simp at hβ

/-- Forward simulation of a single `down` step of `M` in `binarizePDA M`. -/
private lemma binarize_step_down_forward (M : PDA Q T S) {c₁ c₂ : conf M}
    (hlen : c₂.stack.length ≤ c₁.stack.length) (hstep : M.Reaches₁ c₁ c₂) :
    (binarizePDA M).Reaches₁ (liftBinConf M c₁) (liftBinConf M c₂) := by
  rcases c₁ with ⟨q, w₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at hstep
  · rcases reaches₁_push hstep with ⟨a, y_in, p, β, rfl, rfl, ht⟩ | ⟨p, β, rfl, ht⟩
    · have hβlen : β.length ≤ 1 := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have henc := encodeFirstPush_of_len_le_one M p hβlen
      simp only [Reaches₁, step, binarizePDA, binarizeTrans, liftBinConf]
      exact Or.inl ⟨Sum.inl p, β, ⟨(p, β), ht, henc⟩, rfl⟩
    · have hβlen : β.length ≤ 1 := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have henc := encodeFirstPush_of_len_le_one M p hβlen
      rcases w₁ with _ | ⟨a, y_in⟩
      · simp only [Reaches₁, step, binarizePDA, binarizeEps, liftBinConf]
        exact ⟨Sum.inl p, β, ⟨(p, β), ht, henc⟩, rfl⟩
      · simp only [Reaches₁, step, binarizePDA, binarizeEps, liftBinConf]
        exact Or.inr ⟨Sum.inl p, β, ⟨(p, β), ht, henc⟩, rfl⟩

/-- Forward multi-step simulation of `ReachesWithTurns` into `binarizePDA M`. -/
public theorem binarizePDA_forward_withTurns (M : PDA Q T S) {k : ℕ} {up : Bool}
    {c₁ c₂ : conf M} (h : M.ReachesWithTurns k up c₁ c₂) :
    (binarizePDA M).ReachesWithTurns k up (liftBinConf M c₁) (liftBinConf M c₂) := by
  induction h with
  | refl => exact .refl
  | step_up hlen hstep _ ih =>
      exact (binarize_step_up_forward M hlen hstep).trans_zero ih
  | @step_down k₀ a b c hlen hstep _ ih =>
      refine .step_down (c₂ := liftBinConf M b) ?_ (binarize_step_down_forward M hlen hstep) ih
      simpa [liftBinConf] using hlen
  | turn _ ih => exact .turn ih

/-- Characterization of single steps from `Sum.inr qys` in `binarizePDA M`. -/
private lemma binarize_inr_step_inv {M : PDA Q T S} {qys : PushQueue M}
    {w : List T} {stk : List S} {c₂ : conf (binarizePDA M)}
    (hstep : (binarizePDA M).Reaches₁ ⟨Sum.inr qys, w, stk⟩ c₂) :
    ∃ (X : S) (rest : List S) (y : S) (ys' : List S),
      stk = X :: rest ∧ qys.1.2 = y :: ys' ∧ c₂.input = w ∧
      c₂.stack = y :: X :: rest ∧
      ((ys' = [] ∧ c₂.state = Sum.inl qys.1.1) ∨
       (∃ (y' : S) (ys'' : List S) (hq' : (qys.1.1, y' :: ys'') ∈ pushQueueSet M),
          ys' = y' :: ys'' ∧ c₂.state = Sum.inr ⟨(qys.1.1, y' :: ys''), hq'⟩)) := by
  rcases stk with _ | ⟨X, rest⟩
  · simp [Reaches₁, step] at hstep
  · rcases reaches₁_push hstep with ⟨a, y_in, s', δ, rfl, rfl, ht⟩ | ⟨s', δ, rfl, ht⟩
    · exact False.elim ht
    · change (s', δ) ∈ binarizeQueueEps M qys X at ht
      unfold binarizeQueueEps at ht
      rcases hys : qys.1.2 with _ | ⟨y, _ | ⟨y', ys''⟩⟩
      · rw [hys] at ht; exact False.elim ht
      · rw [hys] at ht
        dsimp only at ht
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact ⟨X, rest, y, [], rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hys] at ht
        dsimp only at ht
        have hmem_cur : (qys.1.1, y :: y' :: ys'') ∈ pushQueueSet M := by
          rcases qys with ⟨⟨p, l⟩, hq⟩
          dsimp at hys; subst hys; exact hq
        have hq' := mem_pushQueueSet_tail hmem_cur
        rw [mkQueueState_of_mem hq'] at ht
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact ⟨X, rest, y, y' :: ys'', rfl, rfl, rfl, rfl,
          Or.inr ⟨y', ys'', hq', rfl, rfl⟩⟩

/-- Characterization of single steps from `Sum.inl q` in `binarizePDA M`. -/
private lemma binarize_inl_step_inv {M : PDA Q T S} {q : Q}
    {w : List T} {stk : List S} {c₂ : conf (binarizePDA M)}
    (hstep : (binarizePDA M).Reaches₁ ⟨Sum.inl q, w, stk⟩ c₂) :
    ∃ (Z : S) (α : List S) (p : Q) (β : List S),
      (p, β) ∈ allTransPairs M ∧
      stk = Z :: α ∧
      M.Reaches₁ ⟨q, w, Z :: α⟩ ⟨p, c₂.input, β ++ α⟩ ∧
      c₂ = ⟨(encodeFirstPush M p β).1, c₂.input, (encodeFirstPush M p β).2 ++ α⟩ := by
  rcases stk with _ | ⟨Z, α⟩
  · simp [Reaches₁, step] at hstep
  · rcases reaches₁_push hstep with ⟨a, y_in, s', δ, rfl, rfl, ht⟩ | ⟨s', δ, rfl, ht⟩
    · obtain ⟨⟨p, β⟩, hm, henc⟩ := ht
      have hpβ : (p, β) ∈ allTransPairs M :=
        Or.inl (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Z, hm⟩⟩⟩)
      refine ⟨Z, α, p, β, hpβ, rfl, ?_, ?_⟩
      · simp only [Reaches₁, step, Set.mem_union]
        exact Or.inl ⟨p, β, hm, rfl⟩
      · rw [Prod.ext_iff] at henc
        rcases henc with ⟨rfl, rfl⟩
        rfl
    · obtain ⟨⟨p, β⟩, hm, henc⟩ := ht
      have hpβ : (p, β) ∈ allTransPairs M :=
        Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨Z, hm⟩⟩)
      refine ⟨Z, α, p, β, hpβ, rfl, ?_, ?_⟩
      · rcases w with _ | ⟨a, y_in⟩
        · simp only [Reaches₁, step]
          exact ⟨p, β, hm, rfl⟩
        · simp only [Reaches₁, step, Set.mem_union]
          exact Or.inr ⟨p, β, hm, rfl⟩
      · rw [Prod.ext_iff] at henc
        rcases henc with ⟨rfl, rfl⟩
        rfl

/-- Backward projection of `ReachesWithTurns` from `binarizePDA M` to `M`. -/
private lemma binarizePDA_backward_aux (M : PDA Q T S) {k : ℕ} {up : Bool}
    {c₀ c_end : conf (binarizePDA M)}
    (h : (binarizePDA M).ReachesWithTurns k up c₀ c_end)
    (hend : c_end = ⟨c_end.state, [], []⟩) :
    match c₀.state with
    | Sum.inl q =>
        ∃ qf : Q, c_end.state = Sum.inl qf ∧
          M.ReachesWithTurns k up ⟨q, c₀.input, c₀.stack⟩ ⟨qf, [], []⟩
    | Sum.inr qys =>
        c₀.stack ≠ [] →
        ∃ qf : Q, c_end.state = Sum.inl qf ∧
          (if up = true then
            M.ReachesWithTurns k true
              ⟨qys.1.1, c₀.input, qys.1.2.reverse ++ c₀.stack⟩ ⟨qf, [], []⟩
           else
            ∃ k', k = k' + 1 ∧
              M.ReachesWithTurns k' true
                ⟨qys.1.1, c₀.input, qys.1.2.reverse ++ c₀.stack⟩ ⟨qf, [], []⟩) := by
  induction h with
  | @refl k₀ up₀ c =>
      rcases hs : c.state with q | qys
      · refine ⟨q, rfl, ?_⟩
        have hc_in : c.input = [] := congrArg conf.input hend
        have hc_stk : c.stack = [] := congrArg conf.stack hend
        rw [hc_in, hc_stk]
        exact .refl
      · intro hstk_ne
        exact absurd (congrArg conf.stack hend) hstk_ne
  | @step_up k₀ a b c hlen hstep _ ih =>
      have ih' := ih hend
      rcases hsa : a.state with q | qys
      · have ha_eq : a = ⟨Sum.inl q, a.input, a.stack⟩ := by
          rcases a with ⟨sa, wa, stka⟩; simp only at hsa; subst hsa; rfl
        have hstep' : (binarizePDA M).Reaches₁ ⟨Sum.inl q, a.input, a.stack⟩ b :=
          ha_eq ▸ hstep
        obtain ⟨Z, α, p, β, hpβ, hstka, hm_step, hb_eq⟩ := binarize_inl_step_inv hstep'
        rcases hrev : β.reverse with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨y₀, ys⟩⟩⟩
        · rw [encodeFirstPush_of_reverse_nil M p hrev] at hb_eq
          have hb_stk : b.stack = α := congrArg conf.stack hb_eq
          rw [hb_stk, hstka] at hlen
          simp at hlen
        · rw [encodeFirstPush_of_reverse_singleton M p hrev] at hb_eq
          have hβ : β = [z₀] := eq_of_reverse_eq hrev
          rw [hb_eq] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih'
          rw [← hβ] at hm_rest
          refine ⟨qf, hqf, .step_up (c₂ := ⟨p, b.input, β ++ α⟩) ?_ ?_ hm_rest⟩
          · simp [hstka, hβ]
          · rw [hstka]; exact hm_step
        · rw [encodeFirstPush_of_reverse_pair M p hrev] at hb_eq
          have hβ : β = [z₁, z₀] := eq_of_reverse_eq hrev
          rw [hb_eq] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih'
          rw [← hβ] at hm_rest
          refine ⟨qf, hqf, .step_up (c₂ := ⟨p, b.input, β ++ α⟩) ?_ ?_ hm_rest⟩
          · simp [hstka, hβ]
          · rw [hstka]; exact hm_step
        · rw [encodeFirstPush_of_reverse_cons3 hpβ hrev] at hb_eq
          rw [hb_eq] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih' (by simp)
          simp only [↓reduceIte] at hm_rest
          have hβ_eq : (y₀ :: ys).reverse ++ ([z₁, z₀] ++ α) = β ++ α := by
            have hβ := eq_of_reverse_eq hrev
            rw [hβ]; simp [List.append_assoc]
          rw [hβ_eq] at hm_rest
          refine ⟨qf, hqf, .step_up (c₂ := ⟨p, b.input, β ++ α⟩) ?_ ?_ hm_rest⟩
          · have hβlen : 3 ≤ β.length := by
              have := congrArg List.length hrev
              simp at this; omega
            simp only [hstka, List.length_cons, List.length_append]
            omega
          · rw [hstka]; exact hm_step
      · intro _
        have ha_eq : a = ⟨Sum.inr qys, a.input, a.stack⟩ := by
          rcases a with ⟨sa, wa, stka⟩; simp only at hsa; subst hsa; rfl
        have hstep' : (binarizePDA M).Reaches₁ ⟨Sum.inr qys, a.input, a.stack⟩ b :=
          ha_eq ▸ hstep
        obtain ⟨X, rest, y, ys', hstka, hys, hbin, hbstk, hnext⟩ := binarize_inr_step_inv hstep'
        simp only [↓reduceIte]
        rcases hnext with ⟨rfl, hbstate⟩ | ⟨y', ys'', hq', rfl, hbstate⟩
        · rw [hbstate] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih'
          refine ⟨qf, hqf, ?_⟩
          have hstk_eq : b.stack = qys.1.2.reverse ++ a.stack := by
            rw [hys, hstka, hbstk]; rfl
          rwa [← hbin, ← hstk_eq]
        · rw [hbstate] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih' (by simp [hbstk])
          simp only [↓reduceIte] at hm_rest
          refine ⟨qf, hqf, ?_⟩
          have heq_stk : (y' :: ys'').reverse ++ b.stack = qys.1.2.reverse ++ a.stack := by
            rw [hys, hbstk, hstka]
            simp [List.append_assoc]
          rwa [hbin, heq_stk] at hm_rest
  | @step_down k₀ a b c hlen hstep _ ih =>
      have ih' := ih hend
      rcases hsa : a.state with q | qys
      · have ha_eq : a = ⟨Sum.inl q, a.input, a.stack⟩ := by
          rcases a with ⟨sa, wa, stka⟩; simp only at hsa; subst hsa; rfl
        have hstep' : (binarizePDA M).Reaches₁ ⟨Sum.inl q, a.input, a.stack⟩ b :=
          ha_eq ▸ hstep
        obtain ⟨Z, α, p, β, hpβ, hstka, hm_step, hb_eq⟩ := binarize_inl_step_inv hstep'
        rcases hrev : β.reverse with _ | ⟨z₀, _ | ⟨z₁, rest⟩⟩
        · rw [encodeFirstPush_of_reverse_nil M p hrev] at hb_eq
          have hβ : β = [] := eq_of_reverse_eq hrev
          rw [hb_eq] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih'
          have hβ_nil : [] ++ α = β ++ α := by rw [hβ]
          rw [hβ_nil] at hm_rest
          refine ⟨qf, hqf, .step_down (c₂ := ⟨p, b.input, β ++ α⟩) ?_ ?_ hm_rest⟩
          · simp [hstka, hβ]
          · rw [hstka]; exact hm_step
        · rw [encodeFirstPush_of_reverse_singleton M p hrev] at hb_eq
          have hβ : β = [z₀] := eq_of_reverse_eq hrev
          rw [hb_eq] at ih'
          obtain ⟨qf, hqf, hm_rest⟩ := ih'
          rw [← hβ] at hm_rest
          refine ⟨qf, hqf, .step_down (c₂ := ⟨p, b.input, β ++ α⟩) ?_ ?_ hm_rest⟩
          · simp [hstka, hβ]
          · rw [hstka]; exact hm_step
        · cases rest with
          | nil =>
              rw [encodeFirstPush_of_reverse_pair M p hrev] at hb_eq
              have hb_stk : b.stack = [z₁, z₀] ++ α := congrArg conf.stack hb_eq
              rw [hb_stk, hstka] at hlen
              simp at hlen
          | cons y₀ ys =>
              rw [encodeFirstPush_of_reverse_cons3 hpβ hrev] at hb_eq
              have hb_stk : b.stack = [z₁, z₀] ++ α := congrArg conf.stack hb_eq
              rw [hb_stk, hstka] at hlen
              simp at hlen
      · intro _
        have ha_eq : a = ⟨Sum.inr qys, a.input, a.stack⟩ := by
          rcases a with ⟨sa, wa, stka⟩; simp only at hsa; subst hsa; rfl
        have hstep' : (binarizePDA M).Reaches₁ ⟨Sum.inr qys, a.input, a.stack⟩ b :=
          ha_eq ▸ hstep
        obtain ⟨X, rest, y, _, hstka, _, _, hbstk, _⟩ := binarize_inr_step_inv hstep'
        rw [hstka, hbstk] at hlen
        simp at hlen
  | @turn k₀ up₀ a b _ ih =>
      have ih' := ih hend
      rcases hsa : a.state with q | qys
      · rw [hsa] at ih'
        obtain ⟨qf, hqf, hm⟩ := ih'
        exact ⟨qf, hqf, .turn hm⟩
      · intro hstk_ne
        rw [hsa] at ih'
        obtain ⟨qf, hqf, hm⟩ := ih' hstk_ne
        refine ⟨qf, hqf, ?_⟩
        cases up₀ with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hm ⊢
            exact ⟨k₀, rfl, hm⟩
        | true =>
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hm ⊢
            obtain ⟨k', rfl, hk'⟩ := hm
            exact hk'.mono (by omega)

/-- `binarizePDA M` preserves `acceptsByEmptyStackWithTurns k` for all `k : ℕ`. -/
@[simp]
public theorem binarizePDA_acceptsByEmptyStackWithTurns (M : PDA Q T S) (k : ℕ) :
    (binarizePDA M).acceptsByEmptyStackWithTurns k = M.acceptsByEmptyStackWithTurns k := by
  ext w
  constructor
  · rintro ⟨s_end, hreach⟩
    have hback := binarizePDA_backward_aux M hreach rfl
    obtain ⟨qf, _, hm⟩ := hback
    exact ⟨qf, hm⟩
  · rintro ⟨qf, hm⟩
    exact ⟨Sum.inl qf, binarizePDA_forward_withTurns M hm⟩

end Binarize

end PDA

end
