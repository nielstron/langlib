module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.DeterministicPushdown.Definition
public import Langlib.Automata.FiniteState.Inclusion.DeterministicPushdown
public import Langlib.Automata.FiniteState.Equivalence.Regular
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
import Langlib.Automata.DeterministicPushdown.Basics.Determinism
import Mathlib.Computability.NFA

@[expose]
public section

/-! # Finite-Turn Deterministic Pushdown Automata

This file formalizes `k`-turn and finite-turn deterministic pushdown automata (DPDAs).

## Main definitions

- `DPDA.ReachesWithTurns`: deterministic reachability tracking the number of stack-height
  direction turns (`up` vs `down`), starting in the non-decreasing (`up = true`) phase.
- `DPDA.acceptsByFinalStateWithTurns`: language accepted by a DPDA using at most `k` turns.
- `DPDA.stampTurns`: syntactic phase-stamped DPDA `M.stampTurns k` over state set
  `Q × Fin (k + 1)` that increments the phase counter in a single step whenever a transition
  reverses stack direction, introducing zero extra `ε`-transitions and preserving `no_mixed`.
- `DPDA.IsSyntacticKTurn`: predicate that every reachable run of `M` makes at most `k` turns.
- `is_kTurnDPDA`, `kTurnDPDA.Class`: language class of `k`-turn DPDAs.
- `is_FiniteTurnDPDA`, `FiniteTurnDPDA.Class`: language class of finite-turn DPDAs.

## Main theorems

- `DPDA.stampTurns_acceptsByFinalState`: `(M.stampTurns k).acceptsByFinalState =
    M.acceptsByFinalStateWithTurns k`.
- `DPDA.stampTurns_isSyntacticKTurn`: `M.stampTurns k` syntactically makes at most `k` turns
  along every run.
- `is_kTurnDPDA_iff_acceptsWithTurns`: syntactic and semantic `k`-turn DPDA acceptance define
  the same language class.
- `is_kTurnDPDA_zero_iff_is_DFA`, `kTurnDPDA_zero_eq_RG`: `0`-turn DPDAs recognize precisely
  the regular languages.
-/

open PDA Relation

namespace DPDA

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Reachability in `M.toPDA` making `k` turns between non-decreasing (`up = true`) and
non-increasing (`up = false`) stack-height phases, starting in `up = true` at `0` turns. -/
public inductive ReachesWithTurns (M : DPDA Q T S) :
    ℕ → Bool → PDA.conf M.toPDA → PDA.conf M.toPDA → Prop where
  | refl (c : PDA.conf M.toPDA) :
      M.ReachesWithTurns 0 true c c
  | step_up {k : ℕ} {c₁ c₂ c₃ : PDA.conf M.toPDA}
      (h₁ : M.ReachesWithTurns k true c₁ c₂)
      (h₂ : @PDA.Reaches₁ Q T S _ _ _ M.toPDA c₂ c₃)
      (hlen : c₂.stack.length ≤ c₃.stack.length) :
      M.ReachesWithTurns k true c₁ c₃
  | step_down {k : ℕ} {c₁ c₂ c₃ : PDA.conf M.toPDA}
      (h₁ : M.ReachesWithTurns k false c₁ c₂)
      (h₂ : @PDA.Reaches₁ Q T S _ _ _ M.toPDA c₂ c₃)
      (hlen : c₃.stack.length ≤ c₂.stack.length) :
      M.ReachesWithTurns k false c₁ c₃
  | turn {k : ℕ} {up : Bool} {c₁ c₂ : PDA.conf M.toPDA}
      (h : M.ReachesWithTurns k up c₁ c₂) :
      M.ReachesWithTurns (k + 1) (!up) c₁ c₂

/-- The `up` direction flag is determined by the parity of the turn counter `k`. -/
public theorem ReachesWithTurns.up_eq {M : DPDA Q T S} {k : ℕ} {up : Bool}
    {c₁ c₂ : PDA.conf M.toPDA} (h : M.ReachesWithTurns k up c₁ c₂) :
    up = (k % 2 == 0) := by
  induction h with
  | refl => rfl
  | step_up _ _ _ ih => exact ih
  | step_down _ _ _ ih => exact ih
  | @turn t dir _ _ _ ih =>
      rw [ih]
      cases hmod : t % 2 with
      | zero =>
          have h1 : (t + 1) % 2 = 1 := by omega
          simp [h1]
      | succ m =>
          have hm : m = 0 := by omega
          subst hm
          have h0 : (t + 1) % 2 = 0 := by omega
          simp [h0]

/-- Every turn-bounded computation is an ordinary PDA computation. -/
public theorem ReachesWithTurns.toReaches {M : DPDA Q T S} {k : ℕ} {up : Bool}
    {c₁ c₂ : PDA.conf M.toPDA} (h : M.ReachesWithTurns k up c₁ c₂) :
    @PDA.Reaches Q T S _ _ _ M.toPDA c₁ c₂ := by
  induction h with
  | refl => exact ReflTransGen.refl
  | step_up _ hstep _ ih => exact ih.tail hstep
  | step_down _ hstep _ ih => exact ih.tail hstep
  | turn _ ih => exact ih

/-- Pad a `t`-turn computation with `k - t` empty turns at the end to reach exact turn count `k`. -/
public theorem ReachesWithTurns.padTurns {M : DPDA Q T S} {t k : ℕ} (htk : t ≤ k) {up : Bool}
    {c₁ c₂ : PDA.conf M.toPDA} (h : M.ReachesWithTurns t up c₁ c₂) :
    M.ReachesWithTurns k (k % 2 == 0) c₁ c₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction d with
  | zero =>
      have hup := h.up_eq
      subst hup
      simpa using h
  | succ d ih =>
      have hd : M.ReachesWithTurns (t + d) ((t + d) % 2 == 0) c₁ c₂ := ih (by omega)
      have hturn := hd.turn
      have hup := hturn.up_eq
      rw [Nat.add_succ]
      simpa [← hup] using hturn

/-- Language accepted by a DPDA via final state using at most `k` turns. -/
public def acceptsByFinalStateWithTurns (M : DPDA Q T S) (k : ℕ) : Language T :=
  { w : List T | ∃ t ≤ k, ∃ up : Bool, ∃ q ∈ M.final_states, ∃ γ : List S,
      M.ReachesWithTurns t up ⟨M.initial_state, w, [M.start_symbol]⟩ ⟨q, [], γ⟩ }

public theorem mem_acceptsByFinalStateWithTurns_iff_exact (M : DPDA Q T S) (k : ℕ) (w : List T) :
    w ∈ M.acceptsByFinalStateWithTurns k ↔
      ∃ q ∈ M.final_states, ∃ γ : List S,
        M.ReachesWithTurns k (k % 2 == 0) ⟨M.initial_state, w, [M.start_symbol]⟩ ⟨q, [], γ⟩ := by
  constructor
  · rintro ⟨t, htk, up, q, hq, γ, hreach⟩
    exact ⟨q, hq, γ, hreach.padTurns htk⟩
  · rintro ⟨q, hq, γ, hreach⟩
    exact ⟨k, le_rfl, k % 2 == 0, q, hq, γ, hreach⟩

public theorem acceptsByFinalStateWithTurns_mono (M : DPDA Q T S) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    M.acceptsByFinalStateWithTurns k₁ ≤ M.acceptsByFinalStateWithTurns k₂ := by
  rintro w ⟨t, htk₁, up, q, hq, γ, hreach⟩
  exact ⟨t, le_trans htk₁ hk, up, q, hq, γ, hreach⟩

public theorem acceptsByFinalStateWithTurns_le_acceptsByFinalState (M : DPDA Q T S) (k : ℕ) :
    M.acceptsByFinalStateWithTurns k ≤ M.acceptsByFinalState := by
  rintro w ⟨_, _, _, q, hq, γ, hreach⟩
  exact ⟨q, hq, γ, hreach.toReaches⟩

/-- Predicate that every reachable run of `M` from an initial configuration makes at most `k`
turns. -/
public def IsSyntacticKTurn (M : DPDA Q T S) (k : ℕ) : Prop :=
  ∀ (w : List T) (c : PDA.conf M.toPDA),
    @PDA.Reaches Q T S _ _ _ M.toPDA ⟨M.initial_state, w, [M.start_symbol]⟩ c →
      ∃ t ≤ k, ∃ up : Bool,
        M.ReachesWithTurns t up ⟨M.initial_state, w, [M.start_symbol]⟩ c

public theorem IsSyntacticKTurn.mono {M : DPDA Q T S} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : M.IsSyntacticKTurn k₁) : M.IsSyntacticKTurn k₂ := by
  intro w c hreach
  obtain ⟨t, ht, up, hturns⟩ := h w c hreach
  exact ⟨t, le_trans ht hk, up, hturns⟩

public theorem IsSyntacticKTurn.acceptsByFinalStateWithTurns_eq {M : DPDA Q T S} {k : ℕ}
    (h : M.IsSyntacticKTurn k) :
    M.acceptsByFinalStateWithTurns k = M.acceptsByFinalState := by
  apply le_antisymm (M.acceptsByFinalStateWithTurns_le_acceptsByFinalState k)
  rintro w ⟨q, hq, γ, hreach⟩
  obtain ⟨t, ht, up, hturns⟩ := h w ⟨q, [], γ⟩ hreach
  exact ⟨t, ht, up, q, hq, γ, hturns⟩

/-! ## Phase-Stamped `k`-Turn DPDA (`stampTurns`) -/

/-- Check whether replacing one top stack symbol by `β` fits phase `t` (`even` = non-decreasing,
`odd` = non-increasing). -/
public def fitsPhase (t : ℕ) (β : List S) : Bool :=
  if t % 2 == 0 then decide (1 ≤ β.length) else decide (β.length ≤ 1)

omit [Fintype Q] [Fintype T] [Fintype S] in
/-- If a replacement `β` does not fit phase `t`, it necessarily fits phase `t + 1`. -/
public theorem fitsPhase_succ_of_eq_false {t : ℕ} {β : List S}
    (h : fitsPhase t β = false) :
    fitsPhase (t + 1) β = true := by
  have h10 : ((1 : ℕ) == 0) = false := rfl
  have h00 : ((0 : ℕ) == 0) = true := rfl
  unfold fitsPhase at h ⊢
  cases hmod : t % 2 with
  | zero =>
      rw [hmod, h00, if_pos rfl, decide_eq_false_iff_not] at h
      have h1 : (t + 1) % 2 = 1 := by omega
      rw [h1, h10]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      omega
  | succ m =>
      have hm : m = 0 := by omega
      subst hm
      rw [hmod, h10] at h
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
      have h0 : (t + 1) % 2 = 0 := by omega
      rw [h0, h00, if_pos rfl, decide_eq_true_eq]
      omega

/-- Stamp a single transition output `(p, β)` at phase `t : Fin (k + 1)`: stay at `t` if `β` fits
`t`, otherwise advance to `t + 1` in the same step if `t + 1 ≤ k`, else block (`none`). -/
public def stampOut (k : ℕ) (t : Fin (k + 1)) (out : Q × List S) :
    Option ((Q × Fin (k + 1)) × List S) :=
  if fitsPhase t.val out.2 then
    some ((out.1, t), out.2)
  else if h : t.val + 1 < k + 1 then
    some ((out.1, ⟨t.val + 1, h⟩), out.2)
  else
    none

/-- Syntactic phase-stamped `k`-turn restriction of a DPDA `M`. -/
public def stampTurns (M : DPDA Q T S) (k : ℕ) : DPDA (Q × Fin (k + 1)) T S where
  initial_state := (M.initial_state, ⟨0, Nat.zero_lt_succ k⟩)
  start_symbol := M.start_symbol
  final_states := { qt | qt.1 ∈ M.final_states }
  transition qt a Z := (M.transition qt.1 a Z).bind (stampOut k qt.2)
  epsilon_transition qt Z := (M.epsilon_transition qt.1 Z).bind (stampOut k qt.2)
  no_mixed := by
    intro qt Z hε a
    have hMε : M.epsilon_transition qt.1 Z ≠ none := by
      intro hnone
      simp [hnone] at hε
    have hMδ := M.no_mixed qt.1 Z hMε a
    simp [hMδ]

/-- Project a configuration of `M.stampTurns k` to `M`. -/
public def stampErase (M : DPDA Q T S) (k : ℕ)
    (c : PDA.conf (M.stampTurns k).toPDA) : PDA.conf M.toPDA :=
  ⟨c.state.1, c.input, c.stack⟩

omit [Fintype Q] [Fintype T] [Fintype S] in
private theorem stampOut_eq_some_iff {k : ℕ} {t t' : Fin (k + 1)} {p p' : Q} {β β' : List S} :
    stampOut k t (p, β) = some ((p', t'), β') ↔
      p' = p ∧ β' = β ∧
        ((fitsPhase t.val β = true ∧ t' = t) ∨
          (fitsPhase t.val β = false ∧ t'.val = t.val + 1)) := by
  unfold stampOut
  cases hfit : fitsPhase t.val β with
  | true =>
      constructor
      · intro h
        obtain ⟨hpt, hβ⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨hp, ht⟩ := Prod.mk.inj hpt
        exact ⟨hp.symm, hβ.symm, Or.inl ⟨rfl, ht.symm⟩⟩
      · rintro ⟨rfl, rfl, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
        · rfl
        · cases hbad
  | false =>
      by_cases hlt : t.val + 1 < k + 1
      · rw [if_neg Bool.false_ne_true, dif_pos hlt]
        constructor
        · intro h
          obtain ⟨hpt, hβ⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨hp, ht⟩ := Prod.mk.inj hpt
          exact ⟨hp.symm, hβ.symm, Or.inr ⟨rfl, congrArg Fin.val ht.symm⟩⟩
        · rintro ⟨rfl, rfl, ⟨hbad, _⟩ | ⟨_, ht'⟩⟩
          · cases hbad
          · have htFin : (⟨t.val + 1, hlt⟩ : Fin (k + 1)) = t' := Fin.ext ht'.symm
            rw [htFin]
      · rw [if_neg Bool.false_ne_true, dif_neg hlt]
        constructor
        · intro h
          cases h
        · rintro ⟨_, _, ⟨hbad, _⟩ | ⟨_, ht'⟩⟩
          · cases hbad
          · have := t'.isLt
            omega

/-- Structural characterization of one step of `M.stampTurns k`: projects to `M` and either keeps
`t` with `fitsPhase t β = true` or advances `t` to `t + 1` with `fitsPhase (t + 1) β = true`. -/
public theorem stampTurns_step_info (M : DPDA Q T S) (k : ℕ)
    {c d : PDA.conf (M.stampTurns k).toPDA}
    (hstep : @PDA.Reaches₁ (Q × Fin (k + 1)) T S _ _ _ (M.stampTurns k).toPDA c d) :
    @PDA.Reaches₁ Q T S _ _ _ M.toPDA (M.stampErase k c) (M.stampErase k d) ∧
      ∃ Z rest β, c.stack = Z :: rest ∧ d.stack = β ++ rest ∧
        ((fitsPhase c.state.2.val β = true ∧ d.state.2 = c.state.2) ∨
          (fitsPhase c.state.2.val β = false ∧
            fitsPhase d.state.2.val β = true ∧
            d.state.2.val = c.state.2.val + 1)) := by
  rcases c with ⟨⟨q, t⟩, input, stack⟩
  rcases d with ⟨⟨q', t'⟩, input', stack'⟩
  cases stack with
  | nil => simp [PDA.Reaches₁, PDA.step] at hstep
  | cons Z rest =>
      rcases PDA.reaches₁_push hstep with hread | heps
      · rcases hread with ⟨a, tail, ⟨p', t₂⟩, β', hinput, hd, hmem⟩
        subst input
        obtain ⟨hqt, rfl, rfl⟩ := PDA.conf.mk.inj hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqt
        cases hM : M.transition q a Z with
        | none => simp [stampTurns, hM] at hmem
        | some out =>
            rcases out with ⟨p, β⟩
            have hstamp : stampOut k t (p, β) = some ((q', t'), β') := by
              cases hs : stampOut k t (p, β) <;>
                simp [stampTurns, hM, hs] at hmem
              exact congrArg some hmem.symm
            obtain ⟨rfl, rfl, hphase⟩ := stampOut_eq_some_iff.mp hstamp
            refine ⟨?_, Z, rest, β', rfl, rfl, ?_⟩
            · exact Or.inl ⟨q', β', by simp [hM], rfl⟩
            · rcases hphase with ⟨hf, rfl⟩ | ⟨hf, hsucc⟩
              · exact Or.inl ⟨hf, rfl⟩
              · refine Or.inr ⟨hf, ?_, hsucc⟩
                rw [hsucc]
                exact fitsPhase_succ_of_eq_false hf
      · rcases heps with ⟨⟨p', t₂⟩, β', hd, hmem⟩
        obtain ⟨hqt, rfl, rfl⟩ := PDA.conf.mk.inj hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqt
        cases hM : M.epsilon_transition q Z with
        | none => simp [stampTurns, hM] at hmem
        | some out =>
            rcases out with ⟨p, β⟩
            have hstamp : stampOut k t (p, β) = some ((q', t'), β') := by
              cases hs : stampOut k t (p, β) <;>
                simp [stampTurns, hM, hs] at hmem
              exact congrArg some hmem.symm
            obtain ⟨rfl, rfl, hphase⟩ := stampOut_eq_some_iff.mp hstamp
            refine ⟨?_, Z, rest, β', rfl, rfl, ?_⟩
            · cases input' with
              | nil => exact ⟨q', β', by simp [hM], rfl⟩
              | cons a tail => exact Or.inr ⟨q', β', by simp [hM], rfl⟩
            · rcases hphase with ⟨hf, rfl⟩ | ⟨hf, hsucc⟩
              · exact Or.inl ⟨hf, rfl⟩
              · refine Or.inr ⟨hf, ?_, hsucc⟩
                rw [hsucc]
                exact fitsPhase_succ_of_eq_false hf

private theorem step_reachesWithTurns_of_fitsPhase {Q' : Type} [Fintype Q']
    (N : DPDA Q' T S) {t : ℕ} {c₁ c₂ c₃ : PDA.conf N.toPDA}
    {Z : S} {rest β : List S}
    (h₁ : N.ReachesWithTurns t (t % 2 == 0) c₁ c₂)
    (hstep : @PDA.Reaches₁ Q' T S _ _ _ N.toPDA c₂ c₃)
    (hc₂ : c₂.stack = Z :: rest) (hc₃ : c₃.stack = β ++ rest)
    (hfit : fitsPhase t β = true) :
    N.ReachesWithTurns t (t % 2 == 0) c₁ c₃ := by
  unfold fitsPhase at hfit
  by_cases heven : (t % 2 == 0) = true
  · rw [heven] at h₁ hfit ⊢
    simp only [↓reduceIte, decide_eq_true_eq] at hfit
    refine h₁.step_up hstep ?_
    rw [hc₂, hc₃]
    simp only [List.length_cons, List.length_append]
    omega
  · have hfalse : (t % 2 == 0) = false := Bool.eq_false_iff.mpr heven
    rw [hfalse] at h₁ hfit ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfit
    refine h₁.step_down hstep ?_
    rw [hc₂, hc₃]
    simp only [List.length_cons, List.length_append]
    omega

/-- Any computation of `M.stampTurns k` starting at phase `0` induces both a turn-bounded run on
`M.stampTurns k` itself and a turn-bounded run on `M`, with turn count equal to the ending phase. -/
public theorem stampTurns_reaches_sound (M : DPDA Q T S) (k : ℕ)
    {q₀ : Q} {w₀ : List T} {γ₀ : List S} {c : PDA.conf (M.stampTurns k).toPDA}
    (h : @PDA.Reaches (Q × Fin (k + 1)) T S _ _ _ (M.stampTurns k).toPDA
      ⟨(q₀, ⟨0, Nat.zero_lt_succ k⟩), w₀, γ₀⟩ c) :
    (M.stampTurns k).ReachesWithTurns c.state.2.val (c.state.2.val % 2 == 0)
        ⟨(q₀, ⟨0, Nat.zero_lt_succ k⟩), w₀, γ₀⟩ c ∧
      M.ReachesWithTurns c.state.2.val (c.state.2.val % 2 == 0)
        ⟨q₀, w₀, γ₀⟩ (M.stampErase k c) := by
  induction h with
  | refl =>
      exact ⟨ReachesWithTurns.refl _, ReachesWithTurns.refl _⟩
  | @tail d e _ hstep ih =>
      obtain ⟨ihStamp, ihM⟩ := ih
      obtain ⟨hstepM, Z, rest, β, hdStack, heStack, hphase⟩ :=
        M.stampTurns_step_info k hstep
      rcases hphase with ⟨hfit, htEq⟩ | ⟨_, hfitNext, hsucc⟩
      · rw [htEq]
        exact ⟨step_reachesWithTurns_of_fitsPhase (M.stampTurns k) ihStamp hstep hdStack heStack hfit,
          step_reachesWithTurns_of_fitsPhase M ihM hstepM hdStack heStack hfit⟩
      · have hturnStamp : (M.stampTurns k).ReachesWithTurns e.state.2.val
            (e.state.2.val % 2 == 0) ⟨(q₀, ⟨0, Nat.zero_lt_succ k⟩), w₀, γ₀⟩ d := by
          have ht := ihStamp.turn
          rw [← hsucc] at ht
          have hup := ht.up_eq
          rwa [hup] at ht
        have hturnM : M.ReachesWithTurns e.state.2.val
            (e.state.2.val % 2 == 0) ⟨q₀, w₀, γ₀⟩ (M.stampErase k d) := by
          have ht := ihM.turn
          rw [← hsucc] at ht
          have hup := ht.up_eq
          rwa [hup] at ht
        exact ⟨step_reachesWithTurns_of_fitsPhase (M.stampTurns k)
            hturnStamp hstep hdStack heStack hfitNext,
          step_reachesWithTurns_of_fitsPhase M
            hturnM hstepM hdStack heStack hfitNext⟩

/-- Every `t`-turn run of `M` with `t ≤ k` lifts to a run of `M.stampTurns k` ending at some phase
`t' ≤ t`. -/
public theorem stampTurns_reaches_complete (M : DPDA Q T S) (k : ℕ)
    {t : ℕ} {up : Bool} {c₁ c₂ : PDA.conf M.toPDA}
    (h : M.ReachesWithTurns t up c₁ c₂) (htk : t ≤ k) :
    ∃ t' : Fin (k + 1), t'.val ≤ t ∧
      @PDA.Reaches (Q × Fin (k + 1)) T S _ _ _ (M.stampTurns k).toPDA
        ⟨(c₁.state, ⟨0, Nat.zero_lt_succ k⟩), c₁.input, c₁.stack⟩
        ⟨(c₂.state, t'), c₂.input, c₂.stack⟩ := by
  revert htk
  induction h with
  | refl c =>
      intro _
      exact ⟨⟨0, Nat.zero_lt_succ k⟩, le_rfl, ReflTransGen.refl⟩
  | @step_up t₀ c₁ c₂ c₃ h₁ hstep hlen ih =>
      intro htk
      obtain ⟨t', ht', hreach⟩ := ih htk
      have hpar : (t₀ % 2 == 0) = true := h₁.up_eq.symm
      rcases c₂ with ⟨q₂, w₂, γ₂⟩
      rcases c₃ with ⟨q₃, w₃, γ₃⟩
      cases γ₂ with
      | nil => simp [PDA.Reaches₁, PDA.step] at hstep
      | cons Z rest =>
          have hfit_t₀ : ∀ β : List S, γ₃ = β ++ rest → fitsPhase t₀ β = true := by
            intro β hγ₃
            subst hγ₃
            simp only [List.length_cons, List.length_append] at hlen
            unfold fitsPhase
            rw [hpar]
            simp only [↓reduceIte, decide_eq_true_eq]
            omega
          rcases PDA.reaches₁_push hstep with hread | heps
          · rcases hread with ⟨a, tail, p, β, rfl, hc₃, hmem⟩
            obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hc₃
            have hM : M.transition q₂ a Z = some (q₃, β) := by
              cases hm : M.transition q₂ a Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
            have hf₀ := hfit_t₀ β rfl
            cases hfit' : fitsPhase t'.val β with
            | true =>
                refine ⟨t', ht', hreach.tail ?_⟩
                exact Or.inl ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
            | false =>
                have hne : t'.val ≠ t₀ := by
                  intro heq
                  rw [heq, hf₀] at hfit'
                  cases hfit'
                have hlt : t'.val + 1 < k + 1 := by omega
                refine ⟨⟨t'.val + 1, hlt⟩, by simp; omega, hreach.tail ?_⟩
                exact Or.inl ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                  by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
          · rcases heps with ⟨p, β, hc₃, hmem⟩
            obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hc₃
            have hM : M.epsilon_transition q₂ Z = some (q₃, β) := by
              cases hm : M.epsilon_transition q₂ Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
            have hf₀ := hfit_t₀ β rfl
            cases hfit' : fitsPhase t'.val β with
            | true =>
                refine ⟨t', ht', hreach.tail ?_⟩
                cases w₃ with
                | nil => exact ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
                | cons a tail =>
                    exact Or.inr ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
            | false =>
                have hne : t'.val ≠ t₀ := by
                  intro heq
                  rw [heq, hf₀] at hfit'
                  cases hfit'
                have hlt : t'.val + 1 < k + 1 := by omega
                refine ⟨⟨t'.val + 1, hlt⟩, by simp; omega, hreach.tail ?_⟩
                cases w₃ with
                | nil =>
                    exact ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                      by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
                | cons a tail =>
                    exact Or.inr ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                      by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
  | @step_down t₀ c₁ c₂ c₃ h₁ hstep hlen ih =>
      intro htk
      obtain ⟨t', ht', hreach⟩ := ih htk
      have hpar : (t₀ % 2 == 0) = false := h₁.up_eq.symm
      rcases c₂ with ⟨q₂, w₂, γ₂⟩
      rcases c₃ with ⟨q₃, w₃, γ₃⟩
      cases γ₂ with
      | nil => simp [PDA.Reaches₁, PDA.step] at hstep
      | cons Z rest =>
          have hfit_t₀ : ∀ β : List S, γ₃ = β ++ rest → fitsPhase t₀ β = true := by
            intro β hγ₃
            subst hγ₃
            simp only [List.length_cons, List.length_append] at hlen
            unfold fitsPhase
            rw [hpar]
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            omega
          rcases PDA.reaches₁_push hstep with hread | heps
          · rcases hread with ⟨a, tail, p, β, rfl, hc₃, hmem⟩
            obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hc₃
            have hM : M.transition q₂ a Z = some (q₃, β) := by
              cases hm : M.transition q₂ a Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
            have hf₀ := hfit_t₀ β rfl
            cases hfit' : fitsPhase t'.val β with
            | true =>
                refine ⟨t', ht', hreach.tail ?_⟩
                exact Or.inl ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
            | false =>
                have hne : t'.val ≠ t₀ := by
                  intro heq
                  rw [heq, hf₀] at hfit'
                  cases hfit'
                have hlt : t'.val + 1 < k + 1 := by omega
                refine ⟨⟨t'.val + 1, hlt⟩, by simp; omega, hreach.tail ?_⟩
                exact Or.inl ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                  by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
          · rcases heps with ⟨p, β, hc₃, hmem⟩
            obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj hc₃
            have hM : M.epsilon_transition q₂ Z = some (q₃, β) := by
              cases hm : M.epsilon_transition q₂ Z <;> simp [hm] at hmem
              exact congrArg some hmem.symm
            have hf₀ := hfit_t₀ β rfl
            cases hfit' : fitsPhase t'.val β with
            | true =>
                refine ⟨t', ht', hreach.tail ?_⟩
                cases w₃ with
                | nil => exact ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
                | cons a tail =>
                    exact Or.inr ⟨(q₃, t'), β, by simp [stampTurns, hM, stampOut, hfit'], rfl⟩
            | false =>
                have hne : t'.val ≠ t₀ := by
                  intro heq
                  rw [heq, hf₀] at hfit'
                  cases hfit'
                have hlt : t'.val + 1 < k + 1 := by omega
                refine ⟨⟨t'.val + 1, hlt⟩, by simp; omega, hreach.tail ?_⟩
                cases w₃ with
                | nil =>
                    exact ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                      by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
                | cons a tail =>
                    exact Or.inr ⟨(q₃, ⟨t'.val + 1, hlt⟩), β,
                      by simp [stampTurns, hM, stampOut, hfit', hlt], rfl⟩
  | @turn t₀ dir _ _ _ ih =>
      intro htk
      obtain ⟨t', ht', hreach⟩ := ih (by omega)
      exact ⟨t', by omega, hreach⟩

/-- `M.stampTurns k` syntactically makes at most `k` turns along every reachable run. -/
public theorem stampTurns_isSyntacticKTurn (M : DPDA Q T S) (k : ℕ) :
    (M.stampTurns k).IsSyntacticKTurn k := by
  intro w c hreach
  have hsound := (M.stampTurns_reaches_sound k hreach).1
  exact ⟨c.state.2.val, Nat.lt_succ_iff.mp c.state.2.isLt, c.state.2.val % 2 == 0, hsound⟩

/-- Phase-stamping `M` with `k` turns recognizes `M.acceptsByFinalStateWithTurns k` by ordinary
final-state acceptance. -/
public theorem stampTurns_acceptsByFinalState (M : DPDA Q T S) (k : ℕ) :
    (M.stampTurns k).acceptsByFinalState = M.acceptsByFinalStateWithTurns k := by
  ext w
  constructor
  · rintro ⟨⟨q, t⟩, hfinal, γ, hreach⟩
    have hsound := (M.stampTurns_reaches_sound k hreach).2
    exact ⟨t.val, Nat.lt_succ_iff.mp t.isLt, t.val % 2 == 0, q, hfinal, γ, hsound⟩
  · rintro ⟨t, htk, up, q, hq, γ, hturns⟩
    obtain ⟨t', _, hreach⟩ := M.stampTurns_reaches_complete k hturns htk
    exact ⟨(q, t'), hq, γ, hreach⟩

end DPDA

/-! ## `k`-Turn and Finite-Turn DPDA Language Classes -/

variable {T : Type} [Fintype T]

/-- A language `L` is accepted by a `k`-turn DPDA if some DPDA syntactically bounded by `k` turns
recognizes `L` via final-state acceptance. -/
public def is_kTurnDPDA (k : ℕ) (L : Language T) : Prop :=
  ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S) (M : DPDA Q T S),
    M.IsSyntacticKTurn k ∧ M.acceptsByFinalState = L

/-- Syntactic `k`-turn DPDA acceptance is equivalent to `acceptsByFinalStateWithTurns k` on an
arbitrary DPDA, via `DPDA.stampTurns`. -/
public theorem is_kTurnDPDA_iff_acceptsWithTurns (k : ℕ) (L : Language T) :
    is_kTurnDPDA k L ↔
      ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S) (M : DPDA Q T S),
        M.acceptsByFinalStateWithTurns k = L := by
  constructor
  · rintro ⟨Q, S, hQ, hS, M, hsyn, rfl⟩
    exact ⟨Q, S, hQ, hS, M, hsyn.acceptsByFinalStateWithTurns_eq⟩
  · rintro ⟨Q, S, hQ, hS, M, rfl⟩
    let : Fintype Q := hQ
    let : Fintype S := hS
    exact ⟨Q × Fin (k + 1), S, inferInstance, inferInstance, M.stampTurns k,
      M.stampTurns_isSyntacticKTurn k, M.stampTurns_acceptsByFinalState k⟩

/-- The class of languages recognized by `k`-turn DPDAs. -/
public def kTurnDPDA.Class (k : ℕ) : Set (Language T) :=
  Set.ofPred (is_kTurnDPDA k)

/-- A language `L` is accepted by a finite-turn DPDA if it is accepted by a `k`-turn DPDA for some
`k : ℕ`. -/
public def is_FiniteTurnDPDA (L : Language T) : Prop :=
  ∃ k : ℕ, is_kTurnDPDA k L

/-- The class of languages recognized by finite-turn DPDAs. -/
public def FiniteTurnDPDA.Class : Set (Language T) :=
  Set.ofPred is_FiniteTurnDPDA

public theorem is_kTurnDPDA_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {L : Language T}
    (h : is_kTurnDPDA k₁ L) : is_kTurnDPDA k₂ L := by
  rcases h with ⟨Q, S, hQ, hS, M, hsyn, hL⟩
  exact ⟨Q, S, hQ, hS, M, hsyn.mono hk, hL⟩

public theorem kTurnDPDA_subclass_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kTurnDPDA.Class (T := T) k₁ ⊆ kTurnDPDA.Class k₂ :=
  fun _ h => is_kTurnDPDA_mono hk h

public theorem is_FiniteTurnDPDA_of_is_kTurnDPDA {k : ℕ} {L : Language T}
    (h : is_kTurnDPDA k L) : is_FiniteTurnDPDA L :=
  ⟨k, h⟩

public theorem kTurnDPDA_subclass_FiniteTurnDPDA (k : ℕ) :
    kTurnDPDA.Class (T := T) k ⊆ FiniteTurnDPDA.Class :=
  fun _ h => ⟨k, h⟩

public theorem is_DPDA_of_is_kTurnDPDA {k : ℕ} {L : Language T}
    (h : is_kTurnDPDA k L) : is_DPDA L := by
  rcases h with ⟨Q, S, hQ, hS, M, _, hL⟩
  exact ⟨Q, S, hQ, hS, M, hL⟩

public theorem is_DPDA_of_is_FiniteTurnDPDA {L : Language T}
    (h : is_FiniteTurnDPDA L) : is_DPDA L := by
  rcases h with ⟨_, hk⟩
  exact is_DPDA_of_is_kTurnDPDA hk

public theorem FiniteTurnDPDA_subclass_DPDA :
    FiniteTurnDPDA.Class (T := T) ⊆ DPDA.Class :=
  fun _ h => is_DPDA_of_is_FiniteTurnDPDA h

/-! ## Characterization of `0`-Turn DPDAs as Regular Languages -/

namespace ZeroTurnDPDA

section

variable {Q S : Type} [Fintype Q] [Fintype S]

/-- `ε`-step on `(state, topStackSymbol)` for a non-popping DPDA. -/
private def EpsTopStep (M : DPDA Q T S) (x y : Q × S) : Prop :=
  ∃ δ : List S, M.epsilon_transition x.1 x.2 = some (y.1, y.2 :: δ)

/-- Input-reading step on `(state, topStackSymbol)` for a non-popping DPDA. -/
private def ReadTopStep (M : DPDA Q T S) (x : Q × S) (a : T) (y : Q × S) : Prop :=
  M.epsilon_transition x.1 x.2 = none ∧
    ∃ δ : List S, M.transition x.1 a x.2 = some (y.1, y.2 :: δ)

/-- NFA over `Q × S` tracking the control state and top stack symbol of `(M.stampTurns 0)`.
Since `stampTurns 0` never pops (`1 ≤ β.length` on every transition), symbols below the stack top
are never exposed or inspected. -/
private noncomputable def topNFA (M : DPDA (Q × Fin 1) T S) : NFA T ((Q × Fin 1) × S) where
  start := { y | ReflTransGen (EpsTopStep M) (M.initial_state, M.start_symbol) y }
  step x a := { z | ∃ y, ReadTopStep M x a y ∧ ReflTransGen (EpsTopStep M) y z }
  accept := { x | x.1 ∈ M.final_states }

private theorem epsTopStep_reaches (M₀ : DPDA Q T S) {x y : (Q × Fin 1) × S}
    (h : ReflTransGen (EpsTopStep (M₀.stampTurns 0)) x y) :
    ∀ (w : List T) (rest : List S),
      ∃ rest' : List S,
        @PDA.Reaches (Q × Fin 1) T S _ _ _ (M₀.stampTurns 0).toPDA
          ⟨x.1, w, x.2 :: rest⟩ ⟨y.1, w, y.2 :: rest'⟩ := by
  induction h with
  | refl =>
      intro w rest
      exact ⟨rest, ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
      intro w rest
      obtain ⟨rest₁, hreach₁⟩ := ih w rest
      obtain ⟨δ, hε⟩ := hbc
      refine ⟨δ ++ rest₁, hreach₁.tail ?_⟩
      cases w with
      | nil =>
          exact ⟨c.1, c.2 :: δ, by simp [hε], rfl⟩
      | cons a tail =>
          exact Or.inr ⟨c.1, c.2 :: δ, by simp [hε], rfl⟩

private theorem evalFrom_topNFA_forward (M₀ : DPDA Q T S)
    {S₀ : Set ((Q × Fin 1) × S)} {w : List T} {z : (Q × Fin 1) × S}
    (hz : z ∈ (topNFA (M₀.stampTurns 0)).evalFrom S₀ w) :
    ∃ x ∈ S₀, ∀ rest : List S, ∃ rest' : List S,
      @PDA.Reaches (Q × Fin 1) T S _ _ _ (M₀.stampTurns 0).toPDA
        ⟨x.1, w, x.2 :: rest⟩ ⟨z.1, [], z.2 :: rest'⟩ := by
  induction w generalizing S₀ z with
  | nil =>
      exact ⟨z, hz, fun rest => ⟨rest, ReflTransGen.refl⟩⟩
  | cons a w ih =>
      simp only [NFA.evalFrom_cons] at hz
      obtain ⟨x_after, hx_after, hrun_w⟩ := ih hz
      obtain ⟨x, hxS₀, y, ⟨_, δ, hread⟩, heps⟩ := NFA.mem_stepSet.mp hx_after
      refine ⟨x, hxS₀, fun rest => ?_⟩
      have hstep₁ : @PDA.Reaches₁ (Q × Fin 1) T S _ _ _ (M₀.stampTurns 0).toPDA
          ⟨x.1, a :: w, x.2 :: rest⟩ ⟨y.1, w, y.2 :: (δ ++ rest)⟩ :=
        Or.inl ⟨y.1, y.2 :: δ, by simp [hread], rfl⟩
      obtain ⟨rest₂, hepsReach⟩ := epsTopStep_reaches M₀ heps w (δ ++ rest)
      obtain ⟨rest₃, hwReach⟩ := hrun_w rest₂
      exact ⟨rest₃, (ReflTransGen.single hstep₁).trans (hepsReach.trans hwReach)⟩

private theorem stampZero_step_cases (M₀ : DPDA Q T S)
    {q : Q × Fin 1} {w : List T} {Z : S} {rest : List S}
    {d : PDA.conf (M₀.stampTurns 0).toPDA}
    (hstep : @PDA.Reaches₁ (Q × Fin 1) T S _ _ _ (M₀.stampTurns 0).toPDA
      ⟨q, w, Z :: rest⟩ d) :
    (∃ y δ, EpsTopStep (M₀.stampTurns 0) (q, Z) y ∧
        d = ⟨y.1, w, y.2 :: (δ ++ rest)⟩) ∨
      (∃ a w' y δ, w = a :: w' ∧
        ReadTopStep (M₀.stampTurns 0) (q, Z) a y ∧
        d = ⟨y.1, w', y.2 :: (δ ++ rest)⟩) := by
  obtain ⟨_, Z', rest', β, hstack₁, hstack₂, hphase⟩ :=
    M₀.stampTurns_step_info 0 hstep
  obtain ⟨rfl, rfl⟩ := List.cons.inj hstack₁
  have ht0 : q.2.val = 0 := Fin.eq_zero q.2 ▸ rfl
  have hfit : DPDA.fitsPhase 0 β = true := by
    rcases hphase with ⟨hf, _⟩ | ⟨_, _, hbad⟩
    · simpa [ht0] using hf
    · have := d.state.2.isLt
      omega
  have hβlen : 1 ≤ β.length := by
    simpa [DPDA.fitsPhase] using hfit
  cases β with
  | nil => simp at hβlen
  | cons Y δ =>
      rcases PDA.reaches₁_push hstep with hread | heps
      · rcases hread with ⟨a, w', p, β', rfl, hd, hmem⟩
        have htr : (M₀.stampTurns 0).transition q a Z = some (p, β') := by
          cases hm : (M₀.stampTurns 0).transition q a Z <;>
            simp [hm] at hmem
          exact congrArg some hmem.symm
        have hnoε : (M₀.stampTurns 0).epsilon_transition q Z = none := by
          by_contra hne
          have := (M₀.stampTurns 0).no_mixed q Z hne a
          rw [this] at htr
          cases htr
        have hstackEq : β' ++ rest = (Y :: δ) ++ rest := by
          simpa [hd] using hstack₂
        have hβ' : β' = Y :: δ := List.append_cancel_right hstackEq
        subst hβ'
        exact Or.inr ⟨a, w', (p, Y), δ, rfl, ⟨hnoε, δ, htr⟩, hd⟩
      · rcases heps with ⟨p, β', hd, hmem⟩
        have hε : (M₀.stampTurns 0).epsilon_transition q Z = some (p, β') := by
          cases hm : (M₀.stampTurns 0).epsilon_transition q Z <;>
            simp [hm] at hmem
          exact congrArg some hmem.symm
        have hstackEq : β' ++ rest = (Y :: δ) ++ rest := by
          simpa [hd] using hstack₂
        have hβ' : β' = Y :: δ := List.append_cancel_right hstackEq
        subst hβ'
        exact Or.inl ⟨(p, Y), δ, ⟨δ, hε⟩, hd⟩

private theorem stampZero_reaches_backward_aux (M₀ : DPDA Q T S)
    {c d : PDA.conf (M₀.stampTurns 0).toPDA}
    (hreach : @PDA.Reaches (Q × Fin 1) T S _ _ _ (M₀.stampTurns 0).toPDA c d) :
    ∀ (x : (Q × Fin 1) × S) (rest : List S) (S₀ : Set ((Q × Fin 1) × S)),
      c.state = x.1 → c.stack = x.2 :: rest → d.input = [] →
      (∀ y, ReflTransGen (EpsTopStep (M₀.stampTurns 0)) x y → y ∈ S₀) →
      ∃ Y rest', d.stack = Y :: rest' ∧
        (d.state, Y) ∈ (topNFA (M₀.stampTurns 0)).evalFrom S₀ c.input := by
  induction hreach using ReflTransGen.head_induction_on with
  | refl =>
      intro x rest S₀ hstate hstack hinput hS₀
      refine ⟨x.2, rest, hstack, ?_⟩
      rw [hinput, hstate]
      exact hS₀ x ReflTransGen.refl
  | @head c₁ c₂ hstep _ ih =>
      intro x rest S₀ hstate hstack hinput hS₀
      rcases c₁ with ⟨q₁, w₁, γ₁⟩
      simp only at hstate hstack
      subst q₁
      subst γ₁
      rcases stampZero_step_cases M₀ hstep with ⟨y, δ, heps, rfl⟩ | ⟨a, w', y, δ, rfl, hread, rfl⟩
      · exact ih y (δ ++ rest) S₀ rfl rfl hinput fun z hyz => hS₀ z (ReflTransGen.head heps hyz)
      · simp only [NFA.evalFrom_cons]
        refine ih y (δ ++ rest)
            ((topNFA (M₀.stampTurns 0)).stepSet S₀ a) rfl rfl hinput ?_
        intro z hyz
        exact NFA.mem_stepSet.mpr ⟨x, hS₀ x ReflTransGen.refl, y, hread, hyz⟩

private theorem topNFA_accepts (M₀ : DPDA Q T S) :
    (topNFA (M₀.stampTurns 0)).accepts = (M₀.stampTurns 0).acceptsByFinalState := by
  ext w
  constructor
  · rintro ⟨z, hzFinal, hzEval⟩
    obtain ⟨x, hxStart, hrun⟩ := evalFrom_topNFA_forward M₀ hzEval
    obtain ⟨rest₁, hepsInit⟩ := epsTopStep_reaches M₀ hxStart w []
    obtain ⟨rest₂, hrunRest⟩ := hrun rest₁
    exact ⟨z.1, hzFinal, z.2 :: rest₂, hepsInit.trans hrunRest⟩
  · rintro ⟨qf, hqf, γf, hreach⟩
    obtain ⟨Yf, _, _, hzEval⟩ := stampZero_reaches_backward_aux M₀ hreach
      ((M₀.stampTurns 0).initial_state, (M₀.stampTurns 0).start_symbol) []
      (topNFA (M₀.stampTurns 0)).start rfl rfl rfl (fun _ hy => hy)
    exact ⟨(qf, Yf), hqf, hzEval⟩

end

end ZeroTurnDPDA

/-- Every DFA-recognizable language is accepted by a `0`-turn DPDA. -/
public theorem is_kTurnDPDA_zero_of_is_DFA {L : Language T} (hL : is_DFA L) :
    is_kTurnDPDA 0 L := by
  rw [is_kTurnDPDA_iff_acceptsWithTurns]
  obtain ⟨Q, hQ, M, rfl⟩ := hL
  let : Fintype Q := hQ
  refine ⟨Q, Unit, inferInstance, inferInstance, DPDA_of_DFA M, ?_⟩
  ext w
  constructor
  · intro hw
    have hw' : w ∈ (DPDA_of_DFA M).acceptsByFinalState :=
      (DPDA_of_DFA M).acceptsByFinalStateWithTurns_le_acceptsByFinalState 0 hw
    rwa [DPDA_of_DFA_accepts M] at hw'
  · intro hw
    rw [DFA.mem_accepts] at hw
    refine ⟨0, le_rfl, true, M.eval w, hw, [()], ?_⟩
    have hrun : ∀ (q : Q) (u : List T),
        (DPDA_of_DFA M).ReachesWithTurns 0 true
          ⟨M.start, w, [()]⟩ ⟨q, u, [()]⟩ →
        (DPDA_of_DFA M).ReachesWithTurns 0 true
          ⟨M.start, w, [()]⟩ ⟨M.evalFrom q u, [], [()]⟩ := by
      intro q u
      induction u generalizing q with
      | nil => exact id
      | cons a u ih =>
          intro hprev
          apply ih (M.step q a)
          refine hprev.step_up ?_ (by simp)
          exact Or.inl ⟨M.step q a, [()], by simp [DPDA_of_DFA], rfl⟩
    exact hrun M.start w (DPDA.ReachesWithTurns.refl _)

/-- Every `0`-turn DPDA language is DFA-recognizable (`IsRegular`). -/
public theorem is_DFA_of_is_kTurnDPDA_zero {L : Language T} (hL : is_kTurnDPDA 0 L) :
    is_DFA L := by
  rw [is_kTurnDPDA_iff_acceptsWithTurns] at hL
  obtain ⟨Q, S, hQ, hS, M, rfl⟩ := hL
  let : Fintype Q := hQ
  let : Fintype S := hS
  rw [← M.stampTurns_acceptsByFinalState 0, ← ZeroTurnDPDA.topNFA_accepts M, ← NFA.toDFA_correct]
  exact ⟨_, inferInstance, _, rfl⟩

/-- `0`-turn DPDAs recognize precisely the DFA-recognizable languages. -/
public theorem is_kTurnDPDA_zero_iff_is_DFA {L : Language T} :
    is_kTurnDPDA 0 L ↔ is_DFA L :=
  ⟨is_DFA_of_is_kTurnDPDA_zero, is_kTurnDPDA_zero_of_is_DFA⟩

/-- `0`-turn DPDAs recognize precisely Mathlib's regular languages. -/
public theorem is_kTurnDPDA_zero_iff_isRegular {L : Language T} :
    is_kTurnDPDA 0 L ↔ L.IsRegular :=
  is_kTurnDPDA_zero_iff_is_DFA

/-- `0`-turn DPDAs recognize precisely the right-regular grammar languages. -/
public theorem is_kTurnDPDA_zero_iff_is_RG {L : Language T} :
    is_kTurnDPDA 0 L ↔ is_RG L :=
  is_kTurnDPDA_zero_iff_isRegular.trans is_RG_iff_isRegular.symm

/-- Class equality `0-Turn DPDA = DFA`. -/
public theorem kTurnDPDA_zero_eq_DFA :
    kTurnDPDA.Class (T := T) 0 = DFA.Class := by
  ext L
  exact is_kTurnDPDA_zero_iff_is_DFA

/-- Class equality `0-Turn DPDA = RG`. -/
public theorem kTurnDPDA_zero_eq_RG :
    kTurnDPDA.Class (T := T) 0 = RG := by
  ext L
  exact is_kTurnDPDA_zero_iff_is_RG

end
