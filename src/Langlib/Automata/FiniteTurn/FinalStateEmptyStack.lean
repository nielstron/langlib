module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.StampTurns
public import Langlib.Automata.Pushdown.Basics.FinalStateEmptyStack
@[expose]
public section

/-! # Final-State vs. Empty-Stack Acceptance for Finite-Turn PDAs

Using syntactic phase-stamping (`PDA.stampTurns`) together with `PDA_FS_to_ES_pda`
and `PDA_ES_to_FS_pda`:
- Every `k`-turn empty-stack language is a `k`-turn final-state language (for all `k`).
- Every `k`-turn final-state language is a `k`-turn empty-stack language whenever `k` is odd
  (`k % 2 = 1`, in particular for **`k = 1`**), and a `(k + 1)`-turn empty-stack language in
  general.
- Consequently, `is_kTurnPDA_emptyStack 1 L ↔ is_kTurnPDA 1 L`, and
  `(∃ k, is_kTurnPDA_emptyStack k L) ↔ is_FiniteTurnPDA L`.
-/

open PDA

section Conversions

variable {T : Type} [Fintype T]

/-- `simulation_step` of `PDA_FS_to_ES_pda` preserves stack-height comparisons, hence lifts
`ReachesWithTurns`. -/
public lemma FS_to_ES_simulation_withTurns {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) {k : ℕ} {up : Bool} {r₁ r₂ : conf M}
    (h : M.ReachesWithTurns k up r₁ r₂) :
    (PDA_FS_to_ES_pda M).ReachesWithTurns k up (liftConf M r₁) (liftConf M r₂) := by
  induction h with
  | refl => exact .refl
  | @step_up k₀ a b c hlen hstep _ ih =>
      refine .step_up (c₂ := liftConf M b) ?_ (simulation_step M a b hstep) ih
      simp only [liftConf, List.length_append, List.length_map]
      omega
  | @step_down k₀ a b c hlen hstep _ ih =>
      refine .step_down (c₂ := liftConf M b) ?_ (simulation_step M a b hstep) ih
      simp only [liftConf, List.length_append, List.length_map]
      omega
  | turn _ ih => exact .turn ih

/-- Draining the stack in state `Sum.inr 1` of `PDA_FS_to_ES_pda M` is a `0`-turn `down` run. -/
public lemma FS_to_ES_drain_withTurns {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) (γ : List (Option S)) :
    (PDA_FS_to_ES_pda M).ReachesWithTurns 0 false ⟨Sum.inr 1, [], γ⟩ ⟨Sum.inr 1, [], []⟩ := by
  induction γ with
  | nil => exact .refl
  | cons Z γ ih =>
      have hstep : (PDA_FS_to_ES_pda M).Reaches₁
          ⟨Sum.inr 1, [], Z :: γ⟩ ⟨Sum.inr 1, [], γ⟩ := by
        simp only [Reaches₁, step, PDA_FS_to_ES_pda, PDA_FS_to_ES_eps]
        exact ⟨Sum.inr 1, [], Set.mem_singleton _, rfl⟩
      exact .step_down (c₂ := ⟨Sum.inr 1, [], γ⟩) (by simp) hstep ih

/-- Entering the drain state from a final state `q ∈ M.final_states` and draining to `[]`
is a `0`-turn `down` run in `PDA_FS_to_ES_pda M`. -/
public lemma FS_to_ES_enter_drain_withTurns {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) {q : Q} (hq : q ∈ M.final_states) (γ : List S) :
    (PDA_FS_to_ES_pda M).ReachesWithTurns 0 false
      (liftConf M ⟨q, [], γ⟩) ⟨Sum.inr 1, [], []⟩ := by
  rcases γ with _ | ⟨Z, γ'⟩
  · have hstep : (PDA_FS_to_ES_pda M).Reaches₁
        ⟨Sum.inl q, [], [none]⟩ ⟨Sum.inr 1, [], []⟩ := by
      simp only [Reaches₁, step, PDA_FS_to_ES_pda, PDA_FS_to_ES_eps, if_pos hq]
      exact ⟨Sum.inr 1, [], Set.mem_singleton _, rfl⟩
    exact .step_down (c₂ := ⟨Sum.inr 1, [], []⟩) (by simp [liftConf]) hstep .refl
  · have hstep : (PDA_FS_to_ES_pda M).Reaches₁
        ⟨Sum.inl q, [], some Z :: (γ'.map some ++ [none])⟩
        ⟨Sum.inr 1, [], γ'.map some ++ [none]⟩ := by
      simp only [Reaches₁, step, PDA_FS_to_ES_pda]
      refine ⟨Sum.inr 1, [], Set.mem_union_right _ ?_, rfl⟩
      simp [hq]
    exact .step_down (c₂ := ⟨Sum.inr 1, [], γ'.map some ++ [none]⟩)
      (by simp [liftConf]) hstep (FS_to_ES_drain_withTurns M _)

/-- Initial push step in `PDA_FS_to_ES_pda M` is a `0`-turn `up` run. -/
public lemma FS_to_ES_init_withTurns {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) (w : List T) :
    (PDA_FS_to_ES_pda M).ReachesWithTurns 0 true
      ⟨Sum.inr 0, w, [none]⟩ (liftConf M ⟨M.initial_state, w, [M.start_symbol]⟩) := by
  have hstep : (PDA_FS_to_ES_pda M).Reaches₁
      ⟨Sum.inr 0, w, [none]⟩ (liftConf M ⟨M.initial_state, w, [M.start_symbol]⟩) := by
    rcases w with _ | ⟨a, w'⟩
    · simp only [Reaches₁, step, PDA_FS_to_ES_pda, PDA_FS_to_ES_eps, liftConf]
      exact ⟨Sum.inl M.initial_state, [some M.start_symbol, none], Set.mem_singleton _, rfl⟩
    · simp only [Reaches₁, step, PDA_FS_to_ES_pda, PDA_FS_to_ES_eps, liftConf]
      exact Or.inr ⟨Sum.inl M.initial_state, [some M.start_symbol, none], Set.mem_singleton _, rfl⟩
  exact .step_up (c₂ := liftConf M ⟨M.initial_state, w, [M.start_symbol]⟩)
    (by simp [liftConf]) hstep .refl

/-- When `k` is odd (`k % 2 = 1`), `PDA_FS_to_ES_pda (M.stampTurns k)` accepts in `k` turns by
empty stack the exact `k`-turn final-state language of `M`. -/
public theorem acceptsByEmptyStackWithTurns_FS_to_ES_of_odd
    {Q S : Type} [Fintype Q] [Fintype S] (M : PDA Q T S) {k : ℕ} (hk : k % 2 = 1) :
    (PDA_FS_to_ES_pda (M.stampTurns k)).acceptsByEmptyStackWithTurns k =
      M.acceptsByFinalStateWithTurns k := by
  let N := M.stampTurns k
  ext w
  constructor
  · rintro ⟨q_end, hreach⟩
    have hw_es : w ∈ (PDA_FS_to_ES_pda N).acceptsByEmptyStack := ⟨q_end, hreach.toReaches⟩
    have hw_fs : w ∈ N.acceptsByFinalState := PDA_FS_to_ES_backward N w hw_es
    rwa [stampTurns_acceptsByFinalState] at hw_fs
  · intro hw
    have hw_fs : w ∈ N.acceptsByFinalState := by rwa [stampTurns_acceptsByFinalState]
    obtain ⟨qt, hqt, γ, hreach_N⟩ := hw_fs
    have hk_N : N.ReachesWithTurns k true ⟨N.initial_state, w, [N.start_symbol]⟩ ⟨qt, [], γ⟩ :=
      stampTurns_isSyntacticKTurn M k w _ hreach_N
    have hinit := FS_to_ES_init_withTurns N w
    have hsim := FS_to_ES_simulation_withTurns N hk_N
    have hdrain := FS_to_ES_enter_drain_withTurns N hqt γ
    have hph : phaseAfter true k = false := phaseAfter_odd true hk
    have hcomb : (PDA_FS_to_ES_pda N).ReachesWithTurns (k + 0) true
        (liftConf N ⟨N.initial_state, w, [N.start_symbol]⟩) ⟨Sum.inr 1, [], []⟩ :=
      hsim.trans (hph.symm ▸ hdrain)
    exact ⟨Sum.inr 1, hinit.trans_zero (by simpa using hcomb)⟩

/-- For any `k : ℕ`, every `k`-turn final-state language is accepted by empty stack in at most
`k + 1` turns (and `k` turns if `k` is odd). -/
public theorem is_kTurnPDA_imp_emptyStack_succ {k : ℕ} {L : Language T}
    (hL : is_kTurnPDA k L) :
    is_kTurnPDA_emptyStack (if k % 2 = 1 then k else k + 1) L := by
  obtain ⟨Q, S, _, _, M, rfl⟩ := hL
  let N := M.stampTurns k
  let k' := if k % 2 = 1 then k else k + 1
  have hk'_odd : k' % 2 = 1 := by
    dsimp [k']
    split_ifs <;> omega
  have hk_le : k ≤ k' := by
    dsimp [k']
    split_ifs <;> omega
  refine ⟨(Q × Fin (k + 1)) ⊕ Fin 2, Option S, inferInstance, inferInstance,
    PDA_FS_to_ES_pda N, ?_⟩
  ext w
  constructor
  · rintro ⟨q_end, hreach⟩
    have hw_es : w ∈ (PDA_FS_to_ES_pda N).acceptsByEmptyStack := ⟨q_end, hreach.toReaches⟩
    have hw_fs : w ∈ N.acceptsByFinalState := PDA_FS_to_ES_backward N w hw_es
    rwa [stampTurns_acceptsByFinalState] at hw_fs
  · intro hw
    have hw_fs : w ∈ N.acceptsByFinalState := by rwa [stampTurns_acceptsByFinalState]
    obtain ⟨qt, hqt, γ, hreach_N⟩ := hw_fs
    have hk_N : N.ReachesWithTurns k' true ⟨N.initial_state, w, [N.start_symbol]⟩ ⟨qt, [], γ⟩ :=
      (stampTurns_isSyntacticKTurn M k w _ hreach_N).mono hk_le
    have hinit := FS_to_ES_init_withTurns N w
    have hsim := FS_to_ES_simulation_withTurns N hk_N
    have hdrain := FS_to_ES_enter_drain_withTurns N hqt γ
    have hph : phaseAfter true k' = false := phaseAfter_odd true hk'_odd
    have hcomb : (PDA_FS_to_ES_pda N).ReachesWithTurns (k' + 0) true
        (liftConf N ⟨N.initial_state, w, [N.start_symbol]⟩) ⟨Sum.inr 1, [], []⟩ :=
      hsim.trans (hph.symm ▸ hdrain)
    exact ⟨Sum.inr 1, hinit.trans_zero (by simpa using hcomb)⟩

/-- Lifting an empty-stack `k`-turn run of `M` (from a non-empty stack) into `PDA_ES_to_FS_pda M`
without increasing the turn count. -/
private lemma ES_to_FS_simulation_to_accept {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) {k : ℕ} {up : Bool} {c₁ : conf M} {q_end : Q}
    (hstk : c₁.stack ≠ [])
    (h : M.ReachesWithTurns k up c₁ ⟨q_end, [], []⟩) :
    (PDA_ES_to_FS_pda M).ReachesWithTurns k up (liftConf_ES M c₁) ⟨Sum.inr 1, [], []⟩ := by
  generalize hc₂ : (⟨q_end, [], []⟩ : conf M) = c₂ at h
  induction h with
  | refl =>
      subst hc₂
      exact absurd rfl hstk
  | @step_up k₀ a b c hlen hstep _ ih =>
      have hb_ne : b.stack ≠ [] := by
        intro hb
        rw [hb, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
        exact hstk hlen
      refine .step_up (c₂ := liftConf_ES M b) ?_ (ES_simulation_step M a b hstep) (ih hb_ne hc₂)
      simp only [liftConf_ES, List.length_append, List.length_map]
      omega
  | @step_down k₀ a b c hlen hstep hrest ih =>
      by_cases hb_ne : b.stack = []
      · subst hc₂
        have hb_eq : b = ⟨q_end, [], []⟩ := by
          rcases b with ⟨qb, wb, stkb⟩
          simp only at hb_ne
          subst hb_ne
          obtain ⟨rfl, _, rfl⟩ := reaches_on_empty_stack hrest.toReaches
          rfl
        subst hb_eq
        have hfin : (PDA_ES_to_FS_pda M).Reaches₁
            (liftConf_ES M ⟨q_end, [], []⟩) ⟨Sum.inr 1, [], []⟩ := by
          simp only [Reaches₁, step, liftConf_ES, List.map_nil, List.nil_append,
            PDA_ES_to_FS_pda, PDA_ES_to_FS_eps]
          exact ⟨Sum.inr 1, [], Set.mem_singleton _, rfl⟩
        have hlast : (PDA_ES_to_FS_pda M).ReachesWithTurns k₀ false
            (liftConf_ES M ⟨q_end, [], []⟩) ⟨Sum.inr 1, [], []⟩ :=
          .step_down (c₂ := ⟨Sum.inr 1, [], []⟩) (by simp [liftConf_ES]) hfin .refl
        refine .step_down (c₂ := liftConf_ES M ⟨q_end, [], []⟩) ?_
          (ES_simulation_step M a ⟨q_end, [], []⟩ hstep) hlast
        simp [liftConf_ES]
      · refine .step_down (c₂ := liftConf_ES M b) ?_
          (ES_simulation_step M a b hstep) (ih hb_ne hc₂)
        simp only [liftConf_ES, List.length_append, List.length_map]
        omega
  | turn _ ih =>
      exact .turn (ih hstk hc₂)

/-- For every `k : ℕ`, `PDA_ES_to_FS_pda (M.stampTurns k)` accepts in `k` turns by final state
the exact `k`-turn empty-stack language of `M`. -/
public theorem acceptsByFinalStateWithTurns_ES_to_FS
    {Q S : Type} [Fintype Q] [Fintype S] (M : PDA Q T S) (k : ℕ) :
    (PDA_ES_to_FS_pda (M.stampTurns k)).acceptsByFinalStateWithTurns k =
      M.acceptsByEmptyStackWithTurns k := by
  let N := M.stampTurns k
  ext w
  constructor
  · rintro ⟨q_f, hqf, γ, hreach⟩
    have hw_fs : w ∈ (PDA_ES_to_FS_pda N).acceptsByFinalState := ⟨q_f, hqf, γ, hreach.toReaches⟩
    have hw_es : w ∈ N.acceptsByEmptyStack := PDA_ES_to_FS_backward N w hw_fs
    rwa [stampTurns_acceptsByEmptyStack] at hw_es
  · intro hw
    have hw_es : w ∈ N.acceptsByEmptyStack := by rwa [stampTurns_acceptsByEmptyStack]
    obtain ⟨qt, hreach_N⟩ := hw_es
    have hk_N : N.ReachesWithTurns k true ⟨N.initial_state, w, [N.start_symbol]⟩ ⟨qt, [], []⟩ :=
      stampTurns_isSyntacticKTurn M k w _ hreach_N
    have hinit_step : (PDA_ES_to_FS_pda N).Reaches₁
        ⟨Sum.inr 0, w, [none]⟩ (liftConf_ES N ⟨N.initial_state, w, [N.start_symbol]⟩) := by
      rcases w with _ | ⟨a, w'⟩
      · simp only [Reaches₁, step, PDA_ES_to_FS_pda, PDA_ES_to_FS_eps, liftConf_ES]
        exact ⟨Sum.inl N.initial_state, [some N.start_symbol, none], Set.mem_singleton _, rfl⟩
      · simp only [Reaches₁, step, PDA_ES_to_FS_pda, PDA_ES_to_FS_eps, liftConf_ES]
        exact Or.inr ⟨Sum.inl N.initial_state, [some N.start_symbol, none],
          Set.mem_singleton _, rfl⟩
    have hinit : (PDA_ES_to_FS_pda N).ReachesWithTurns 0 true
        ⟨Sum.inr 0, w, [none]⟩ (liftConf_ES N ⟨N.initial_state, w, [N.start_symbol]⟩) :=
      .step_up (c₂ := liftConf_ES N ⟨N.initial_state, w, [N.start_symbol]⟩)
        (by simp [liftConf_ES]) hinit_step .refl
    have hsim := ES_to_FS_simulation_to_accept N (by simp) hk_N
    exact ⟨Sum.inr 1, Set.mem_singleton _, [], hinit.trans_zero hsim⟩

/-- Every `k`-turn empty-stack language is a `k`-turn final-state language (for all `k`). -/
public theorem is_kTurnPDA_of_emptyStack {k : ℕ} {L : Language T}
    (hL : is_kTurnPDA_emptyStack k L) : is_kTurnPDA k L := by
  obtain ⟨Q, S, _, _, M, rfl⟩ := hL
  exact ⟨(Q × Fin (k + 1)) ⊕ Fin 2, Option S, inferInstance, inferInstance,
    PDA_ES_to_FS_pda (M.stampTurns k), acceptsByFinalStateWithTurns_ES_to_FS M k⟩

/-- When `k` is odd (`k % 2 = 1`), `k`-turn empty-stack and `k`-turn final-state acceptance
recognize the exact same class of languages. -/
public theorem is_kTurnPDA_emptyStack_iff_is_kTurnPDA_of_odd {k : ℕ} (hk : k % 2 = 1)
    {L : Language T} :
    is_kTurnPDA_emptyStack k L ↔ is_kTurnPDA k L := by
  constructor
  · exact is_kTurnPDA_of_emptyStack
  · intro hL
    have h := is_kTurnPDA_imp_emptyStack_succ hL
    simpa [hk] using h

/-- For **`k = 1`**, `acceptsByEmptyStackWithTurns 1` and `acceptsByFinalStateWithTurns 1`
recognize the exact same language class. -/
@[simp]
public theorem is_kTurnPDA_emptyStack_one_iff {L : Language T} :
    is_kTurnPDA_emptyStack 1 L ↔ is_kTurnPDA 1 L :=
  is_kTurnPDA_emptyStack_iff_is_kTurnPDA_of_odd rfl

/-- `kTurnPDA.EmptyStackClass 1 = kTurnPDA.Class 1`. -/
public theorem kTurnPDA_EmptyStackClass_one_eq_Class_one :
    (kTurnPDA.EmptyStackClass 1 : Set (Language T)) = kTurnPDA.Class 1 := by
  ext L
  exact is_kTurnPDA_emptyStack_one_iff

/-- Finite-turn empty-stack recognizability coincides with `is_FiniteTurnPDA`. -/
public theorem exists_is_kTurnPDA_emptyStack_iff_is_FiniteTurnPDA {L : Language T} :
    (∃ k : ℕ, is_kTurnPDA_emptyStack k L) ↔ is_FiniteTurnPDA L := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, is_kTurnPDA_of_emptyStack hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, is_kTurnPDA_imp_emptyStack_succ hk⟩

/-- Monotonicity of `is_kTurnPDA` in `k`. -/
public theorem is_kTurnPDA_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {L : Language T}
    (hL : is_kTurnPDA k₁ L) : is_kTurnPDA k₂ L := by
  obtain ⟨Q, S, _, _, M, rfl⟩ := hL
  refine ⟨Q × Fin (k₁ + 1), S, inferInstance, inferInstance, M.stampTurns k₁, ?_⟩
  ext w
  constructor
  · rintro ⟨qt, hqt, γ, hr⟩
    have hw : w ∈ (M.stampTurns k₁).acceptsByFinalState := ⟨qt, hqt, γ, hr.toReaches⟩
    rwa [stampTurns_acceptsByFinalState] at hw
  · intro hw
    have hw' : w ∈ (M.stampTurns k₁).acceptsByFinalState := by
      rwa [stampTurns_acceptsByFinalState]
    obtain ⟨qt, hqt, γ, hr⟩ := hw'
    exact ⟨qt, hqt, γ, (stampTurns_isSyntacticKTurn M k₁ w _ hr).mono hk⟩

end Conversions

end
