module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Core
public import Langlib.Automata.FiniteState.Equivalence.Regular
@[expose]
public section

/-! # `0`-Turn PDAs Recognize Exactly the Regular Languages

In a `0`-turn run (`up = true` throughout), stack height never decreases, so stack
symbols strictly below the top of the stack are never exposed or inspected.
- Every `DFA` is simulated by a `0`-turn PDA with stack alphabet `Unit` (`pdaOfDFA`).
- Every `0`-turn PDA is simulated by an `NFA` over state space `Q × S` tracking
  `(state, topOfStack)` saturated under ε-moves (`nfaOfZeroTurnPDA`), hence by a `DFA`.

Therefore `is_kTurnPDA 0 L ↔ is_DFA L` and `kTurnPDA.Class 0 = RG` over `[Fintype T]`.
-/

open PDA

section ZeroTurnRegular

variable {T : Type} [Fintype T]

/-! ## Part 1: `DFA → 0-Turn PDA` -/

/-- Convert a `DFA T σ` into a `0`-turn PDA over stack alphabet `Unit`. -/
public def pdaOfDFA {σ : Type} [Fintype σ] (M : DFA T σ) : PDA σ T Unit where
  initial_state := M.start
  start_symbol := ()
  final_states := M.accept
  transition_fun q a _ := {(M.step q a, [()])}
  transition_fun' _ _ := ∅
  finite _ _ _ := Set.toFinite _
  finite' _ _ := Set.toFinite _

private lemma pdaOfDFA_eval_forward {σ : Type} [Fintype σ] (M : DFA T σ)
    (q : σ) (w : List T) :
    (pdaOfDFA M).ReachesWithTurns 0 true ⟨q, w, [()]⟩ ⟨M.evalFrom q w, [], [()]⟩ := by
  induction w generalizing q with
  | nil => exact .refl
  | cons a w ih =>
      have hstep : (pdaOfDFA M).Reaches₁ ⟨q, a :: w, [()]⟩ ⟨M.step q a, w, [()]⟩ := by
        simp only [Reaches₁, step, pdaOfDFA]
        exact Or.inl ⟨M.step q a, [()], Set.mem_singleton _, rfl⟩
      exact .step_up (c₂ := ⟨M.step q a, w, [()]⟩) (by simp) hstep (ih (M.step q a))

private lemma pdaOfDFA_reaches_inv {σ : Type} [Fintype σ] (M : DFA T σ)
    {c₁ c₂ : conf (pdaOfDFA M)} (h : (pdaOfDFA M).Reaches c₁ c₂)
    (hstk : c₁.stack = [()]) (hc₂ : c₂.input = []) :
    c₂.state = M.evalFrom c₁.state c₁.input ∧ c₂.stack = [()] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      simp [hc₂, hstk]
  | @head a b hstep _ ih =>
      rcases a with ⟨qa, wa, stka⟩
      simp only at hstk
      subst hstk
      rcases reaches₁_push hstep with ⟨x, y, p, β, rfl, rfl, ht⟩ | ⟨p, β, rfl, ht⟩
      · simp only [pdaOfDFA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        simpa [DFA.evalFrom] using ih rfl
      · simp [pdaOfDFA] at ht

/-- `pdaOfDFA M` accepts in `0` turns precisely `M.accepts`. -/
@[simp]
public theorem pdaOfDFA_acceptsByFinalStateWithTurns {σ : Type} [Fintype σ] (M : DFA T σ) :
    (pdaOfDFA M).acceptsByFinalStateWithTurns 0 = M.accepts := by
  ext w
  constructor
  · rintro ⟨q, hq, γ, hreach⟩
    obtain ⟨rfl, _⟩ := pdaOfDFA_reaches_inv M hreach.toReaches rfl rfl
    exact hq
  · intro hw
    exact ⟨M.evalFrom M.start w, hw, [()], pdaOfDFA_eval_forward M M.start w⟩

/-! ## Part 2: `0-Turn PDA → NFA / DFA` -/

/-- Non-decreasing ε-step on `(state, topOfStack)` pairs. -/
public def epsStep0 {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) : (Q × S) → (Q × S) → Prop
  | (q, Z), (p, Y) => ∃ δ : List S, (p, Y :: δ) ∈ M.transition_fun' q Z

/-- Non-decreasing `a`-reading step on `(state, topOfStack)` pairs. -/
public def readStep0 {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) (a : T) : (Q × S) → (Q × S) → Prop
  | (q, Z), (p, Y) => ∃ δ : List S, (p, Y :: δ) ∈ M.transition_fun q a Z

/-- Reflexive-transitive ε-closure on `Q × S`. -/
public def epsClosure0 {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) (A : Set (Q × S)) : Set (Q × S) :=
  { s' | ∃ s ∈ A, Relation.ReflTransGen (epsStep0 M) s s' }

/-- Finite-state NFA over `Q × S` recognizing `M.acceptsByFinalStateWithTurns 0`. -/
public def nfaOfZeroTurnPDA {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) : NFA T (Q × S) where
  start := epsClosure0 M {(M.initial_state, M.start_symbol)}
  step s a := epsClosure0 M { s_mid | readStep0 M a s s_mid }
  accept := { s | s.1 ∈ M.final_states }

omit [Fintype T] in
private lemma nfa_evalFrom_mono {σ : Type} (N : NFA T σ) {S₁ S₂ : Set σ}
    (hsub : S₁ ⊆ S₂) (w : List T) :
    N.evalFrom S₁ w ⊆ N.evalFrom S₂ w := by
  induction w generalizing S₁ S₂ with
  | nil => exact hsub
  | cons a w ih =>
      apply ih
      intro s' hs'
      rw [NFA.mem_stepSet] at hs' ⊢
      obtain ⟨s, hs, hstep⟩ := hs'
      exact ⟨s, hsub hs, hstep⟩

private lemma zeroTurn_to_nfa {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) {c₁ c₂ : conf M}
    (h : M.ReachesWithTurns 0 true c₁ c₂)
    {q₁ : Q} {Z₁ : S} {α₁ : List S}
    (hc₁ : c₁ = ⟨q₁, c₁.input, Z₁ :: α₁⟩) (hc₂ : c₂.input = []) :
    ∃ Z₂ : S, ∃ α₂ : List S, c₂.stack = Z₂ :: α₂ ∧
      (c₂.state, Z₂) ∈ (nfaOfZeroTurnPDA M).evalFrom (epsClosure0 M {(q₁, Z₁)}) c₁.input := by
  generalize hk : (0 : ℕ) = k at h
  generalize hup : true = up at h
  induction h generalizing q₁ Z₁ α₁ with
  | @refl _ _ c =>
      have hq_eq : c.state = q₁ := congrArg conf.state hc₁
      refine ⟨Z₁, α₁, by rw [hc₁], ?_⟩
      rw [hq_eq, hc₂]
      exact ⟨(q₁, Z₁), Set.mem_singleton _, Relation.ReflTransGen.refl⟩
  | @step_up k₀ a b c hlen hstep _ ih =>
      have hw_a : a = ⟨q₁, a.input, Z₁ :: α₁⟩ := hc₁
      rcases a with ⟨qa, wa, stka⟩
      injection hw_a with hqa _ hstka
      subst qa stka
      rcases reaches₁_push hstep with ⟨x, y, p, β, rfl, rfl, ht⟩ | ⟨p, β, rfl, ht⟩
      · rcases β with _ | ⟨Y, δ⟩
        · simp at hlen
        · obtain ⟨Z₂, α₂, hstk_c, heval⟩ :=
            ih (q₁ := p) (Z₁ := Y) (α₁ := δ ++ α₁) (by simp [List.cons_append]) hc₂ hk rfl
          refine ⟨Z₂, α₂, hstk_c, ?_⟩
          have hsub : epsClosure0 M {(p, Y)} ⊆
              (nfaOfZeroTurnPDA M).stepSet (epsClosure0 M {(q₁, Z₁)}) x := by
            intro s' ⟨_, hs_eq, heps⟩
            rw [Set.mem_singleton_iff] at hs_eq
            subst hs_eq
            rw [NFA.mem_stepSet]
            refine ⟨(q₁, Z₁), ⟨(q₁, Z₁), Set.mem_singleton _, Relation.ReflTransGen.refl⟩, ?_⟩
            exact ⟨(p, Y), ⟨δ, ht⟩, heps⟩
          exact nfa_evalFrom_mono (nfaOfZeroTurnPDA M) hsub y heval
      · rcases β with _ | ⟨Y, δ⟩
        · simp at hlen
        · obtain ⟨Z₂, α₂, hstk_c, heval⟩ :=
            ih (q₁ := p) (Z₁ := Y) (α₁ := δ ++ α₁) (by simp [List.cons_append]) hc₂ hk rfl
          refine ⟨Z₂, α₂, hstk_c, ?_⟩
          have hsub : epsClosure0 M {(p, Y)} ⊆ epsClosure0 M {(q₁, Z₁)} := by
            intro s' ⟨_, hs_eq, heps⟩
            rw [Set.mem_singleton_iff] at hs_eq
            subst hs_eq
            exact ⟨(q₁, Z₁), Set.mem_singleton _,
              Relation.ReflTransGen.head ⟨δ, ht⟩ heps⟩
          exact nfa_evalFrom_mono (nfaOfZeroTurnPDA M) hsub wa heval
  | step_down => cases hup
  | turn => omega

private lemma epsStep0_reachesWithTurns {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) {s₁ s₂ : Q × S}
    (h : Relation.ReflTransGen (epsStep0 M) s₁ s₂) (w : List T) (α : List S) :
    ∃ α' : List S,
      M.ReachesWithTurns 0 true ⟨s₁.1, w, s₁.2 :: α⟩ ⟨s₂.1, w, s₂.2 :: α'⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing α with
  | refl => exact ⟨α, .refl⟩
  | @head s_a s_b hstep _ ih =>
      rcases s_a with ⟨qa, Za⟩
      rcases s_b with ⟨qb, Zb⟩
      obtain ⟨δ, hδ⟩ := hstep
      have h1 : M.Reaches₁ ⟨qa, w, Za :: α⟩ ⟨qb, w, Zb :: (δ ++ α)⟩ := by
        rcases w with _ | ⟨x, w'⟩
        · simp only [Reaches₁, step]
          exact ⟨qb, Zb :: δ, hδ, rfl⟩
        · simp only [Reaches₁, step, Set.mem_union]
          exact Or.inr ⟨qb, Zb :: δ, hδ, rfl⟩
      obtain ⟨α', hrest⟩ := ih (δ ++ α)
      exact ⟨α', .step_up (c₂ := ⟨qb, w, Zb :: (δ ++ α)⟩) (by simp) h1 hrest⟩

private lemma nfa_evalFrom_to_zeroTurn {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) (w : List T) (S₀ : Set (Q × S)) {sf : Q × S}
    (h : sf ∈ (nfaOfZeroTurnPDA M).evalFrom S₀ w) :
    ∃ s₀ ∈ S₀, ∀ α : List S, ∃ αf : List S,
      M.ReachesWithTurns 0 true ⟨s₀.1, w, s₀.2 :: α⟩ ⟨sf.1, [], sf.2 :: αf⟩ := by
  induction w generalizing S₀ with
  | nil =>
      exact ⟨sf, h, fun α => ⟨α, .refl⟩⟩
  | cons a y ih =>
      obtain ⟨s₁, hs₁, hrun₁⟩ := ih ((nfaOfZeroTurnPDA M).stepSet S₀ a) h
      rw [NFA.mem_stepSet] at hs₁
      obtain ⟨s₀, hs₀, s_mid, ⟨δ, hread⟩, heps⟩ := hs₁
      refine ⟨s₀, hs₀, fun α => ?_⟩
      rcases s₀ with ⟨q₀, Z₀⟩
      rcases s_mid with ⟨qm, Zm⟩
      have hstep1 : M.Reaches₁ ⟨q₀, a :: y, Z₀ :: α⟩ ⟨qm, y, Zm :: (δ ++ α)⟩ := by
        simp only [Reaches₁, step, Set.mem_union]
        exact Or.inl ⟨qm, Zm :: δ, hread, rfl⟩
      obtain ⟨α₁, heps_run⟩ := epsStep0_reachesWithTurns M heps y (δ ++ α)
      obtain ⟨αf, hrest⟩ := hrun₁ α₁
      refine ⟨αf, .step_up (c₂ := ⟨qm, y, Zm :: (δ ++ α)⟩) (by simp) hstep1
        (heps_run.trans_zero hrest)⟩

/-- `nfaOfZeroTurnPDA M` accepts precisely `M.acceptsByFinalStateWithTurns 0`. -/
@[simp]
public theorem nfaOfZeroTurnPDA_accepts {Q S : Type} [Fintype Q] [Fintype S]
    (M : PDA Q T S) :
    (nfaOfZeroTurnPDA M).accepts = M.acceptsByFinalStateWithTurns 0 := by
  ext w
  constructor
  · rintro ⟨sf, hsf_acc, hsf_eval⟩
    obtain ⟨s₀, hs₀_start, hrun⟩ :=
      nfa_evalFrom_to_zeroTurn M w (nfaOfZeroTurnPDA M).start hsf_eval
    obtain ⟨s_init, h_eq, heps₀⟩ := hs₀_start
    rw [Set.mem_singleton_iff] at h_eq
    subst h_eq
    obtain ⟨α₀, hrun₀⟩ := epsStep0_reachesWithTurns M heps₀ w []
    obtain ⟨αf, hrunf⟩ := hrun α₀
    exact ⟨sf.1, hsf_acc, sf.2 :: αf, hrun₀.trans_zero hrunf⟩
  · rintro ⟨qf, hqf, γ, hreach⟩
    obtain ⟨Zf, _, _, heval⟩ := zeroTurn_to_nfa M hreach rfl rfl
    exact ⟨(qf, Zf), hqf, heval⟩

/-! ## Headline Equivalence: `0`-Turn PDA `⇔` Regular -/

/-- Over a finite alphabet, `0`-turn PDAs recognize precisely the `DFA`-recognizable
languages. -/
public theorem is_kTurnPDA_zero_iff_is_DFA {L : Language T} :
    is_kTurnPDA 0 L ↔ is_DFA L := by
  constructor
  · rintro ⟨Q, S, _, _, M, rfl⟩
    refine ⟨Set (Q × S), inferInstance, (nfaOfZeroTurnPDA M).toDFA, ?_⟩
    rw [NFA.toDFA_correct, nfaOfZeroTurnPDA_accepts]
  · rintro ⟨σ, _, M, rfl⟩
    exact ⟨σ, Unit, inferInstance, inferInstance, pdaOfDFA M,
      pdaOfDFA_acceptsByFinalStateWithTurns M⟩

/-- Over a finite alphabet, `0`-turn PDAs recognize precisely the right-regular languages. -/
public theorem is_kTurnPDA_zero_iff_is_RG {L : Language T} :
    is_kTurnPDA 0 L ↔ is_RG L := by
  rw [is_kTurnPDA_zero_iff_is_DFA, is_RG_iff_isRegular]
  rfl

/-- `kTurnPDA.Class 0 = DFA.Class`. -/
public theorem kTurnPDA_Class_zero_eq_DFA :
    (kTurnPDA.Class 0 : Set (Language T)) = DFA.Class := by
  ext L
  exact is_kTurnPDA_zero_iff_is_DFA

/-- `kTurnPDA.Class 0 = RG` over a finite alphabet. -/
public theorem kTurnPDA_Class_zero_eq_RG :
    (kTurnPDA.Class 0 : Set (Language T)) = RG := by
  rw [kTurnPDA_Class_zero_eq_DFA, RG_eq_DFA]

end ZeroTurnRegular

end
