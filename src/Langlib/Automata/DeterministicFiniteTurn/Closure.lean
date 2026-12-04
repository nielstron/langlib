module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.DeterministicFiniteTurn.QuotientRegular
public import Langlib.Automata.DeterministicPushdown.ClosureProperties.Complement
public import Langlib.Classes.DeterministicContextFree.Closure.IntersectionRegular
public import Langlib.Classes.DeterministicContextFree.Closure.Bijection
public import Langlib.Grammars.LR.Equivalence.Endmarker

@[expose]
public section

/-! # Closure Properties of `k`-Turn and Finite-Turn DPDAs

We introduce a syntactic phase-witness criterion `DPDA.HasPhaseWitness` that uniformly proves
`DPDA.IsSyntacticKTurn k` for `M.stampTurns k` and all stack-shape-preserving DPDA constructions:
1. Product with a DFA (`DPDA.productDFA`) — closure under intersection with regular languages.
2. Input pullback and injective renaming (`DPDA.comapInput`, `DPDA.mapInput`).
3. Stack-summary right quotient (`KTurnRightQuotient.quotientDPDA`) — closure under right quotient
   by regular languages.
4. Totalization and complementation (`DPDA.totalizer`, `DPDA.complement`) — closure under
   complementation!
5. Endmarker removal (`is_kTurnDPDA_of_marked_machine`).
-/

open PDA Language Relation

namespace DPDA

section PhaseWitness

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Syntactic witness that a DPDA `M` makes at most `k` turns along every run:
each state carries either an active phase `some t` (`t : Fin (k + 1)`) or `none` (a
height-preserving sink such as `TotalState.drain` where every move has `β.length = 1`). -/
public structure HasPhaseWitness (M : DPDA Q T S) (k : ℕ)
    (phaseOf : Q → Option (Fin (k + 1))) : Prop where
  init : phaseOf M.initial_state = some ⟨0, Nat.zero_lt_succ k⟩
  step_valid :
    ∀ {q p : Q} {Z : S} {β : List S},
      ((∃ a, M.transition q a Z = some (p, β)) ∨ M.epsilon_transition q Z = some (p, β)) →
      match phaseOf q with
      | some t =>
          (phaseOf p = some t ∧ fitsPhase t.val β = true) ∨
          (∃ t' : Fin (k + 1), phaseOf p = some t' ∧
            t'.val = t.val + 1 ∧ fitsPhase t'.val β = true) ∨
          (phaseOf p = none ∧ β.length = 1)
      | none =>
          phaseOf p = none ∧ β.length = 1

private theorem step_reachesWithTurns_of_len_one (M : DPDA Q T S)
    {t : ℕ} {c₁ c₂ c₃ : PDA.conf M.toPDA} {Z : S} {rest β : List S}
    (h₁ : M.ReachesWithTurns t (t % 2 == 0) c₁ c₂)
    (hstep : @PDA.Reaches₁ Q T S _ _ _ M.toPDA c₂ c₃)
    (hc₂ : c₂.stack = Z :: rest) (hc₃ : c₃.stack = β ++ rest)
    (hlen1 : β.length = 1) :
    M.ReachesWithTurns t (t % 2 == 0) c₁ c₃ := by
  by_cases heven : (t % 2 == 0) = true
  · rw [heven] at h₁ ⊢
    refine h₁.step_up hstep ?_
    rw [hc₂, hc₃, List.length_cons, List.length_append, hlen1]
    omega
  · have hfalse : (t % 2 == 0) = false := Bool.eq_false_iff.mpr heven
    rw [hfalse] at h₁ ⊢
    refine h₁.step_down hstep ?_
    rw [hc₂, hc₃, List.length_cons, List.length_append, hlen1]
    omega

private theorem step_reachesWithTurns_of_fit (M : DPDA Q T S)
    {t : ℕ} {c₁ c₂ c₃ : PDA.conf M.toPDA} {Z : S} {rest β : List S}
    (h₁ : M.ReachesWithTurns t (t % 2 == 0) c₁ c₂)
    (hstep : @PDA.Reaches₁ Q T S _ _ _ M.toPDA c₂ c₃)
    (hc₂ : c₂.stack = Z :: rest) (hc₃ : c₃.stack = β ++ rest)
    (hfit : fitsPhase t β = true) :
    M.ReachesWithTurns t (t % 2 == 0) c₁ c₃ := by
  unfold fitsPhase at hfit
  by_cases heven : (t % 2 == 0) = true
  · rw [heven] at h₁ hfit ⊢
    simp only [↓reduceIte, decide_eq_true_eq] at hfit
    refine h₁.step_up hstep ?_
    rw [hc₂, hc₃, List.length_cons, List.length_append]
    omega
  · have hfalse : (t % 2 == 0) = false := Bool.eq_false_iff.mpr heven
    rw [hfalse] at h₁ hfit ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfit
    refine h₁.step_down hstep ?_
    rw [hc₂, hc₃, List.length_cons, List.length_append]
    omega

/-- Any DPDA admitting a syntactic phase witness is syntactically bounded by `k` turns. -/
public theorem HasPhaseWitness.isSyntacticKTurn {M : DPDA Q T S} {k : ℕ}
    {phaseOf : Q → Option (Fin (k + 1))} (hw : M.HasPhaseWitness k phaseOf) :
    M.IsSyntacticKTurn k := by
  intro w c hreach
  suffices hinv : ∃ t : Fin (k + 1),
      (phaseOf c.state = some t ∨ phaseOf c.state = none) ∧
      M.ReachesWithTurns t.val (t.val % 2 == 0) ⟨M.initial_state, w, [M.start_symbol]⟩ c by
    obtain ⟨t, _, hturns⟩ := hinv
    exact ⟨t.val, Nat.lt_succ_iff.mp t.isLt, t.val % 2 == 0, hturns⟩
  induction hreach with
  | refl =>
      exact ⟨⟨0, Nat.zero_lt_succ k⟩, Or.inl hw.init, ReachesWithTurns.refl _⟩
  | @tail d e _ hstep ih =>
      obtain ⟨t, hstate, hturns⟩ := ih
      rcases d with ⟨q, din, dstack⟩
      rcases e with ⟨p, ein, estack⟩
      cases dstack with
      | nil => simp [PDA.Reaches₁, PDA.step] at hstep
      | cons Z rest =>
          have hmove : ∃ β, estack = β ++ rest ∧
              ((∃ a, M.transition q a Z = some (p, β)) ∨
                M.epsilon_transition q Z = some (p, β)) := by
            rcases PDA.reaches₁_push hstep with hread | heps
            · rcases hread with ⟨a, tail, p', β, _, he, hmem⟩
              obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj he
              refine ⟨β, rfl, Or.inl ⟨a, ?_⟩⟩
              cases hm : M.transition q a Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
            · rcases heps with ⟨p', β, he, hmem⟩
              obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj he
              refine ⟨β, rfl, Or.inr ?_⟩
              cases hm : M.epsilon_transition q Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
          obtain ⟨β, hestack, htr⟩ := hmove
          have hv := hw.step_valid htr
          rcases hstate with hsome | hnone
          · rw [hsome] at hv
            rcases hv with ⟨hp, hfit⟩ | ⟨t', hp, hsucc, hfit'⟩ | ⟨hp, hlen1⟩
            · exact ⟨t, Or.inl hp,
                step_reachesWithTurns_of_fit M hturns hstep rfl hestack hfit⟩
            · have hturn : M.ReachesWithTurns t'.val (t'.val % 2 == 0)
                  ⟨M.initial_state, w, [M.start_symbol]⟩ ⟨q, din, Z :: rest⟩ := by
                have ht := hturns.turn
                rw [← hsucc] at ht
                have hup := ht.up_eq
                rwa [hup] at ht
              exact ⟨t', Or.inl hp,
                step_reachesWithTurns_of_fit M hturn hstep rfl hestack hfit'⟩
            · exact ⟨t, Or.inr hp,
                step_reachesWithTurns_of_len_one M hturns hstep rfl hestack hlen1⟩
          · rw [hnone] at hv
            exact ⟨t, Or.inr hv.1,
              step_reachesWithTurns_of_len_one M hturns hstep rfl hestack hv.2⟩

/-- `M.stampTurns k` has canonical phase witness `qt ↦ some qt.2`. -/
public theorem stampTurns_hasPhaseWitness (M : DPDA Q T S) (k : ℕ) :
    (M.stampTurns k).HasPhaseWitness k (fun qt => some qt.2) where
  init := rfl
  step_valid := by
    rintro ⟨q, t⟩ ⟨p, t'⟩ Z β (⟨a, htr⟩ | hε)
    · have hstep : @PDA.Reaches₁ (Q × Fin (k + 1)) T S _ _ _ (M.stampTurns k).toPDA
          ⟨(q, t), [a], [Z]⟩ ⟨(p, t'), [], β⟩ :=
        Or.inl ⟨(p, t'), β, by simp [htr], by simp⟩
      obtain ⟨_, _, _, β', hcons, hβ', hphase⟩ := M.stampTurns_step_info k hstep
      obtain ⟨_, rfl⟩ := List.cons.inj hcons
      simp only [List.append_nil] at hβ'
      subst hβ'
      rcases hphase with ⟨hf, htEq⟩ | ⟨_, hf, hsucc⟩
      · exact Or.inl ⟨congrArg some htEq, hf⟩
      · exact Or.inr (Or.inl ⟨t', rfl, hsucc, hf⟩)
    · have hstep : @PDA.Reaches₁ (Q × Fin (k + 1)) T S _ _ _ (M.stampTurns k).toPDA
          ⟨(q, t), [], [Z]⟩ ⟨(p, t'), [], β⟩ :=
        ⟨(p, t'), β, by simp [hε], by simp⟩
      obtain ⟨_, _, _, β', hcons, hβ', hphase⟩ := M.stampTurns_step_info k hstep
      obtain ⟨_, rfl⟩ := List.cons.inj hcons
      simp only [List.append_nil] at hβ'
      subst hβ'
      rcases hphase with ⟨hf, htEq⟩ | ⟨_, hf, hsucc⟩
      · exact Or.inl ⟨congrArg some htEq, hf⟩
      · exact Or.inr (Or.inl ⟨t', rfl, hsucc, hf⟩)

/-- Every `k`-turn DPDA language has a presentation equipped with a `HasPhaseWitness`. -/
public theorem exists_hasPhaseWitness_of_is_kTurnDPDA {k : ℕ} {L : Language T}
    (hL : is_kTurnDPDA k L) :
    ∃ (Q' S' : Type) (_ : Fintype Q') (_ : Fintype S') (N : DPDA Q' T S')
      (phaseOf : Q' → Option (Fin (k + 1))),
      N.HasPhaseWitness k phaseOf ∧ N.acceptsByFinalState = L := by
  rw [is_kTurnDPDA_iff_acceptsWithTurns] at hL
  obtain ⟨Q₀, S₀, hQ₀, hS₀, M₀, rfl⟩ := hL
  let : Fintype Q₀ := hQ₀
  let : Fintype S₀ := hS₀
  exact ⟨Q₀ × Fin (k + 1), S₀, inferInstance, inferInstance, M₀.stampTurns k,
    fun qt => some qt.2, M₀.stampTurns_hasPhaseWitness k, M₀.stampTurns_acceptsByFinalState k⟩

/-! ## Preservation of `HasPhaseWitness` Under Constructions -/

omit [Fintype Q] [Fintype T] [Fintype S] in
private theorem fitsPhase_of_length_eq {S₂ : Type} {t : ℕ} {β₁ : List S} {β₂ : List S₂}
    (hlen : β₂.length = β₁.length) (h : fitsPhase t β₁ = true) :
    fitsPhase t β₂ = true := by
  unfold fitsPhase at h ⊢
  rw [hlen]
  exact h

public theorem HasPhaseWitness.productDFA {σ : Type} [Fintype σ]
    {M : DPDA Q T S} {k : ℕ} {phaseOf : Q → Option (Fin (k + 1))}
    (hw : M.HasPhaseWitness k phaseOf) (D : DFA T σ) :
    (M.productDFA D).HasPhaseWitness k (fun qs => phaseOf qs.1) where
  init := hw.init
  step_valid := by
    rintro ⟨q, s⟩ ⟨p, s'⟩ Z β (⟨a, htr⟩ | hε)
    · cases hm : M.transition q a Z with
      | none => simp [DPDA.productDFA, hm] at htr
      | some out =>
          rcases out with ⟨q', γ⟩
          simp only [DPDA.productDFA, hm, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨⟨rfl, rfl⟩, rfl⟩
          exact hw.step_valid (Or.inl ⟨a, hm⟩)
    · cases hm : M.epsilon_transition q Z with
      | none => simp [DPDA.productDFA, hm] at hε
      | some out =>
          rcases out with ⟨q', γ⟩
          simp only [DPDA.productDFA, hm, Option.some.injEq, Prod.mk.injEq] at hε
          rcases hε with ⟨⟨rfl, rfl⟩, rfl⟩
          exact hw.step_valid (Or.inr hm)

public theorem HasPhaseWitness.comapInput {T₁ : Type} [Fintype T₁]
    {M : DPDA Q T S} {k : ℕ} {phaseOf : Q → Option (Fin (k + 1))}
    (hw : M.HasPhaseWitness k phaseOf) (f : T₁ → T) :
    (M.comapInput f).HasPhaseWitness k phaseOf where
  init := hw.init
  step_valid := by
    rintro q p Z β (⟨a, htr⟩ | hε)
    · exact hw.step_valid (Or.inl ⟨f a, htr⟩)
    · exact hw.step_valid (Or.inr hε)

public theorem HasPhaseWitness.mapInput {T₂ : Type} [Fintype T₂]
    {M : DPDA Q T S} {k : ℕ} {phaseOf : Q → Option (Fin (k + 1))}
    (hw : M.HasPhaseWitness k phaseOf) (f : T → T₂) (g : T₂ → T) :
    (M.mapInput f g).HasPhaseWitness k phaseOf where
  init := hw.init
  step_valid := by
    rintro q p Z β (⟨b, htr⟩ | hε)
    · classical
      by_cases hex : ∃ a, f a = b
      · simp only [DPDA.mapInput, hex, ↓reduceDIte] at htr
        exact hw.step_valid (Or.inl ⟨g b, htr⟩)
      · simp [DPDA.mapInput, hex] at htr
    · exact hw.step_valid (Or.inr hε)

public theorem HasPhaseWitness.complement
    {M : DPDA Q T S} {k : ℕ} {phaseOf : Q → Option (Fin (k + 1))}
    (hw : M.HasPhaseWitness k phaseOf) :
    M.complement.HasPhaseWitness k phaseOf where
  init := hw.init
  step_valid htr := hw.step_valid htr

public theorem HasPhaseWitness.quotientDPDA {σ : Type} [Fintype σ]
    {M : DPDA Q T S} {k : ℕ} {phaseOf : Q → Option (Fin (k + 1))}
    (hw : M.HasPhaseWitness k phaseOf) (D : DFA T σ) :
    (KTurnRightQuotient.quotientDPDA M D).HasPhaseWitness k (fun st => phaseOf st.1) where
  init := hw.init
  step_valid := by
    rintro ⟨q, b⟩ ⟨p, b'⟩ ⟨Z, below⟩ βAnn (⟨a, htr⟩ | hε)
    · cases hm : M.transition q a Z with
      | none => simp [hm] at htr
      | some out =>
          rcases out with ⟨q', β⟩
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨⟨rfl, rfl⟩, rfl⟩
          have hv := hw.step_valid (Or.inl ⟨a, hm⟩)
          have hlen := KTurnRightQuotient.annotate_length M D below β
          cases hpq : phaseOf q with
          | none =>
              rw [hpq] at hv
              exact ⟨hv.1, by omega⟩
          | some t =>
              rw [hpq] at hv
              rcases hv with ⟨hp, hf⟩ | ⟨t', hp, hs, hf⟩ | ⟨hp, hl⟩
              · exact Or.inl ⟨hp, fitsPhase_of_length_eq hlen hf⟩
              · exact Or.inr (Or.inl ⟨t', hp, hs, fitsPhase_of_length_eq hlen hf⟩)
              · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · cases hm : M.epsilon_transition q Z with
      | none => simp [hm] at hε
      | some out =>
          rcases out with ⟨q', β⟩
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hε
          rcases hε with ⟨⟨rfl, rfl⟩, rfl⟩
          have hv := hw.step_valid (Or.inr hm)
          have hlen := KTurnRightQuotient.annotate_length M D below β
          cases hpq : phaseOf q with
          | none =>
              rw [hpq] at hv
              exact ⟨hv.1, by omega⟩
          | some t =>
              rw [hpq] at hv
              rcases hv with ⟨hp, hf⟩ | ⟨t', hp, hs, hf⟩ | ⟨hp, hl⟩
              · exact Or.inl ⟨hp, fitsPhase_of_length_eq hlen hf⟩
              · exact Or.inr (Or.inl ⟨t', hp, hs, fitsPhase_of_length_eq hlen hf⟩)
              · exact Or.inr (Or.inr ⟨hp, by omega⟩)

private theorem annotatedReplacement_length {M : DPDA Q T S} (A : M.RegularEpsilonAnalysis)
    (below : AnalysisSummary A) (β : List S) :
    (annotatedReplacement A below β).length = β.length := by
  unfold annotatedReplacement
  induction β with
  | nil => rfl
  | cons _ β ih => simp [annotateAbove, ih]

/-- Phase map on `TotalState Q`: `init` is at phase `0`, `sim q _` inherits `phaseOf q`, and
`drain` is a height-preserving sink (`none`). -/
@[reducible] public def totalPhaseOf {k : ℕ} (phaseOf : Q → Option (Fin (k + 1))) :
    TotalState Q → Option (Fin (k + 1))
  | .init => some ⟨0, Nat.zero_lt_succ k⟩
  | .sim q _ => phaseOf q
  | .drain => none

public theorem HasPhaseWitness.totalizer {M : DPDA Q T S} {k : ℕ}
    {phaseOf : Q → Option (Fin (k + 1))} (hw : M.HasPhaseWitness k phaseOf)
    (A : M.RegularEpsilonAnalysis) :
    (DPDA.totalizer A).HasPhaseWitness k (totalPhaseOf phaseOf) where
  init := rfl
  step_valid := by
    classical
    rintro st st' top βTot (⟨a, htr⟩ | hε)
    · cases st with
      | init => simp at htr
      | drain =>
          simp only [Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      | sim q b =>
          cases top with
          | none =>
              simp only [Option.some.injEq, Prod.mk.injEq] at htr
              rcases htr with ⟨rfl, rfl⟩
              cases hpq : phaseOf q <;> simp [totalPhaseOf, hpq]
          | some payload =>
              rcases payload with ⟨Z, below⟩
              cases hMε : M.epsilon_transition q Z with
              | some _ =>
                  by_cases hstop : stopsFromSummary A q (fullSummaryOfTop A (some (Z, below)))
                  · simp [hMε, hstop] at htr
                  · simp only [hMε, hstop, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at htr
                    rcases htr with ⟨rfl, rfl⟩
                    cases hpq : phaseOf q <;> simp [totalPhaseOf, hpq]
              | none =>
                  cases hMδ : M.transition q a Z with
                  | none =>
                      simp only [hMε, hMδ, Option.some.injEq,
                        Prod.mk.injEq] at htr
                      rcases htr with ⟨rfl, rfl⟩
                      cases hpq : phaseOf q <;> simp [totalPhaseOf, hpq]
                  | some out =>
                      rcases out with ⟨p, β⟩
                      simp only [hMε, hMδ, Option.some.injEq,
                        Prod.mk.injEq] at htr
                      rcases htr with ⟨rfl, rfl⟩
                      have hv := hw.step_valid (Or.inl ⟨a, hMδ⟩)
                      have hlen := annotatedReplacement_length A below β
                      dsimp only [totalPhaseOf, simState]
                      cases hpq : phaseOf q with
                      | none =>
                          rw [hpq] at hv
                          dsimp only at hv ⊢
                          exact ⟨hv.1, by omega⟩
                      | some t =>
                          rw [hpq] at hv
                          dsimp only at hv ⊢
                          rcases hv with ⟨hp, hf⟩ | ⟨t', hp, hs, hf⟩ | ⟨hp, hl⟩
                          · exact Or.inl ⟨hp, fitsPhase_of_length_eq hlen hf⟩
                          · exact Or.inr (Or.inl ⟨t', hp, hs, fitsPhase_of_length_eq hlen hf⟩)
                          · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    · cases st with
      | init =>
          cases top with
          | some _ => simp at hε
          | none =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              dsimp only [totalPhaseOf, simState]
              refine Or.inl ⟨hw.init, ?_⟩
              simp [fitsPhase, initialReplacement, annotateAbove]
      | drain => simp at hε
      | sim q b =>
          cases top with
          | none => simp at hε
          | some payload =>
              rcases payload with ⟨Z, below⟩
              cases hMε : M.epsilon_transition q Z with
              | none => simp [hMε] at hε
              | some out =>
                  rcases out with ⟨p, β⟩
                  by_cases hstop : stopsFromSummary A q (fullSummaryOfTop A (some (Z, below)))
                  · simp only [hMε, hstop, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at hε
                    rcases hε with ⟨rfl, rfl⟩
                    have hv := hw.step_valid (Or.inr hMε)
                    have hlen := annotatedReplacement_length A below β
                    dsimp only [totalPhaseOf]
                    cases hpq : phaseOf q with
                    | none =>
                        rw [hpq] at hv
                        dsimp only at hv ⊢
                        exact ⟨hv.1, by omega⟩
                    | some t =>
                        rw [hpq] at hv
                        dsimp only at hv ⊢
                        rcases hv with ⟨hp, hf⟩ | ⟨t', hp, hs, hf⟩ | ⟨hp, hl⟩
                        · exact Or.inl ⟨hp, fitsPhase_of_length_eq hlen hf⟩
                        · exact Or.inr (Or.inl ⟨t', hp, hs, fitsPhase_of_length_eq hlen hf⟩)
                        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
                  · simp [hMε, hstop] at hε

end PhaseWitness

end DPDA

/-! ## Language-Level Closure Theorems for `is_kTurnDPDA` and `is_FiniteTurnDPDA` -/

section Closures

/-- `k`-turn DPDA languages are closed under intersection with regular languages. -/
public theorem is_kTurnDPDA_inter_regular {T : Type} [Fintype T] {k : ℕ}
    {L R : Language T} (hL : is_kTurnDPDA k L) (hR : R.IsRegular) :
    is_kTurnDPDA k (L ⊓ R) := by
  obtain ⟨Q, S, hQ, hS, M, phaseOf, hw, rfl⟩ := DPDA.exists_hasPhaseWitness_of_is_kTurnDPDA hL
  obtain ⟨σ, hσ, D, rfl⟩ := hR
  let : Fintype Q := hQ
  let : Fintype S := hS
  let : Fintype σ := hσ
  exact ⟨Q × σ, S, inferInstance, inferInstance, M.productDFA D,
    (hw.productDFA D).isSyntacticKTurn, M.productDFA_correct D⟩

public theorem kTurnDPDA_closedUnderIntersectionWithRegular {T : Type} [Fintype T] (k : ℕ) :
    ClosedUnderIntersectionWithRegular (α := T) (is_kTurnDPDA k) :=
  fun _ hL _ hR => is_kTurnDPDA_inter_regular hL hR

public theorem is_FiniteTurnDPDA_inter_regular {T : Type} [Fintype T]
    {L R : Language T} (hL : is_FiniteTurnDPDA L) (hR : R.IsRegular) :
    is_FiniteTurnDPDA (L ⊓ R) := by
  obtain ⟨k, hk⟩ := hL
  exact ⟨k, is_kTurnDPDA_inter_regular hk hR⟩

/-- `k`-turn DPDA languages are closed under right quotient by regular languages. -/
public theorem is_kTurnDPDA_rightQuotient_regular {T : Type} [Fintype T] {k : ℕ}
    {L R : Language T} (hL : is_kTurnDPDA k L) (hR : R.IsRegular) :
    is_kTurnDPDA k (L / R) := by
  obtain ⟨Q, S, hQ, hS, M, phaseOf, hw, rfl⟩ := DPDA.exists_hasPhaseWitness_of_is_kTurnDPDA hL
  obtain ⟨σ, hσ, D, rfl⟩ := hR
  let : Fintype Q := hQ
  let : Fintype S := hS
  let : Fintype σ := hσ
  exact ⟨Q × Bool, KTurnRightQuotient.AnnSymbol Q S σ, inferInstance, inferInstance,
    KTurnRightQuotient.quotientDPDA M D,
    (hw.quotientDPDA D).isSyntacticKTurn,
    KTurnRightQuotient.quotientDPDA_correct M D⟩

public theorem kTurnDPDA_closedUnderRightQuotientWithRegular {T : Type} [Fintype T] (k : ℕ) :
    ClosedUnderRightQuotientWithRegular (α := T) (is_kTurnDPDA k) :=
  fun _ hL _ hR => is_kTurnDPDA_rightQuotient_regular hL hR

public theorem is_FiniteTurnDPDA_rightQuotient_regular {T : Type} [Fintype T]
    {L R : Language T} (hL : is_FiniteTurnDPDA L) (hR : R.IsRegular) :
    is_FiniteTurnDPDA (L / R) := by
  obtain ⟨k, hk⟩ := hL
  exact ⟨k, is_kTurnDPDA_rightQuotient_regular hk hR⟩

/-- `k`-turn DPDA languages pull back along arbitrary letter-to-letter maps. -/
public theorem is_kTurnDPDA_comap {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂] {k : ℕ}
    (f : T₁ → T₂) {L : Language T₂} (hL : is_kTurnDPDA k L) :
    is_kTurnDPDA k { w : List T₁ | w.map f ∈ L } := by
  obtain ⟨Q, S, hQ, hS, M, phaseOf, hw, rfl⟩ := DPDA.exists_hasPhaseWitness_of_is_kTurnDPDA hL
  let : Fintype Q := hQ
  let : Fintype S := hS
  exact ⟨Q, S, inferInstance, inferInstance, M.comapInput f,
    (hw.comapInput f).isSyntacticKTurn, M.comap_acceptsByFinalState f⟩

/-- `k`-turn DPDA languages reflect along injective terminal maps. -/
public theorem is_kTurnDPDA_of_map_injective {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂] {k : ℕ}
    {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_kTurnDPDA k (Language.map f L)) :
    is_kTurnDPDA k L := by
  have hpre := is_kTurnDPDA_comap f hL
  have heq : ({ w : List T₁ | w.map f ∈ Language.map f L } : Language T₁) = L := by
    ext w
    constructor
    · rintro ⟨v, hv, hmap⟩
      have hvEq : v = w := List.map_injective_iff.mpr hf hmap
      rwa [← hvEq]
    · intro hw
      exact ⟨w, hw, rfl⟩
  rwa [heq] at hpre

/-- `k`-turn DPDA languages are preserved under injective terminal maps. -/
public theorem is_kTurnDPDA_map_injective {T₁ T₂ : Type} [Nonempty T₁] [Fintype T₁] [Fintype T₂]
    {k : ℕ} {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_kTurnDPDA k L) :
    is_kTurnDPDA k (Language.map f L) := by
  obtain ⟨Q, S, hQ, hS, M, phaseOf, hw, rfl⟩ := DPDA.exists_hasPhaseWitness_of_is_kTurnDPDA hL
  let : Fintype Q := hQ
  let : Fintype S := hS
  exact ⟨Q, S, inferInstance, inferInstance, M.mapInput f (Function.invFun f),
    (hw.mapInput f (Function.invFun f)).isSyntacticKTurn,
    DPDA.map_acceptsByFinalState_of_injective hf M⟩

public theorem is_FiniteTurnDPDA_map_injective {T₁ T₂ : Type} [Nonempty T₁] [Fintype T₁]
    [Fintype T₂] {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_FiniteTurnDPDA L) :
    is_FiniteTurnDPDA (Language.map f L) := by
  obtain ⟨k, hk⟩ := hL
  exact ⟨k, is_kTurnDPDA_map_injective hf hk⟩

public theorem is_FiniteTurnDPDA_of_map_injective {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂]
    {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_FiniteTurnDPDA (Language.map f L)) :
    is_FiniteTurnDPDA L := by
  obtain ⟨k, hk⟩ := hL
  exact ⟨k, is_kTurnDPDA_of_map_injective hf hk⟩

/-- `k`-turn DPDA languages are closed under complementation! -/
public theorem is_kTurnDPDA_complement {T : Type} [Fintype T] {k : ℕ} {L : Language T}
    (hL : is_kTurnDPDA k L) :
    is_kTurnDPDA k Lᶜ := by
  obtain ⟨Q, S, hQ, hS, M, phaseOf, hw, rfl⟩ := DPDA.exists_hasPhaseWitness_of_is_kTurnDPDA hL
  let : Fintype Q := hQ
  let : Fintype S := hS
  obtain ⟨A⟩ := DPDA.hasRegularEpsilonAnalysis M
  refine ⟨DPDA.TotalState Q, DPDA.TotalStackSymbol A, inferInstance, inferInstance,
    (DPDA.totalizer A).complement, ((hw.totalizer A).complement).isSyntacticKTurn, ?_⟩
  rw [DPDA.complement_acceptsByFinalState (DPDA.totalizer A) (DPDA.totalizer_decides A),
    DPDA.totalizer_acceptsByFinalState_eq_original A]

public theorem kTurnDPDA_closedUnderComplement {T : Type} [Fintype T] (k : ℕ) :
    ClosedUnderComplement (α := T) (is_kTurnDPDA k) :=
  fun _ hL => is_kTurnDPDA_complement hL

public theorem is_FiniteTurnDPDA_complement {T : Type} [Fintype T] {L : Language T}
    (hL : is_FiniteTurnDPDA L) :
    is_FiniteTurnDPDA Lᶜ := by
  obtain ⟨k, hk⟩ := hL
  exact ⟨k, is_kTurnDPDA_complement hk⟩

public theorem FiniteTurnDPDA_closedUnderComplement {T : Type} [Fintype T] :
    ClosedUnderComplement (α := T) is_FiniteTurnDPDA :=
  fun _ hL => is_FiniteTurnDPDA_complement hL

/-! ## Removing an Explicit Endmarker for `k`-Turn DPDAs -/

/-- If a `k`-turn DPDA over `Option T` recognizes properly endmarked words of `L`, then `L` itself
is accepted by a `k`-turn DPDA over `T`. -/
public theorem is_kTurnDPDA_of_marked_machine {T : Type} [Fintype T] {k : ℕ}
    (L : Language T) (K : Language (Option T))
    (hK : is_kTurnDPDA k K)
    (hcorrect : ∀ w : List T, w.map some ++ [none] ∈ K ↔ w ∈ L) :
    is_kTurnDPDA k L := by
  have heq : endmarked L = K ⊓ endmarkedShape := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hcorrect w).2 hw, ⟨w, trivial, rfl⟩⟩
    · rintro ⟨hvK, w, _, rfl⟩
      exact ⟨w, (hcorrect w).1 hvK, rfl⟩
  have hend : is_kTurnDPDA k (endmarked L) := by
    rw [heq]
    exact is_kTurnDPDA_inter_regular hK endmarkedShape_isRegular
  have hquot : is_kTurnDPDA k (endmarked L / ({[none]} : Language (Option T))) :=
    is_kTurnDPDA_rightQuotient_regular hend
      (singletonWordLanguage_isRegular ([none] : List (Option T)))
  rw [endmarked_rightQuotient_marker] at hquot
  exact is_kTurnDPDA_of_map_injective (Option.some_injective T) hquot

end Closures

end
