module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.DeterministicLinear.Inclusion.FiniteTurnStrictDCF
public import Langlib.Classes.DeterministicLinear.Closure.Closure
public import Langlib.Examples.AnBnCmDm
import Langlib.Classes.DeterministicContextFree.Examples.A2nBnPosStar
import Langlib.Classes.DeterministicContextFree.Closure.Bijection
import Langlib.Classes.DeterministicContextFree.Examples.AnBnCmDm
import Langlib.Classes.Linear.Examples.AnBnCmDm

@[expose]
public section

/-! # Strict Containment of Deterministic Linear Languages in Finite-Turn DPDAs and `DCF`

1. **`DetLinear ⊂ DCF` over any nontrivial finite alphabet (`2 ≤ Fintype.card T`)**:
   Since `DetLinear = kTurnDPDA.Class 1 ⊆ FiniteTurnDPDA.Class ⊂ DCF`, `quotientNumerator`
   separates `DetLinear` from `DCF` already over binary alphabets!
2. **`DetLinear = kTurnDPDA.Class 1 ⊂ kTurnDPDA.Class 3 ⊆ FiniteTurnDPDA.Class` (`4 ≤ Fintype.card T`)**:
   The two-block language `anbncmdm = {0ⁿ1ⁿ2ᵐ3ᵐ}` is recognized by the `3`-turn DPDA
   `DCFAnBnCmDm.dpda` (`anbncmdm_is_kTurnDPDA_three`), while `anbncmdm_not_is_Linear` implies it
   is not deterministic linear (`= kTurnDPDA.Class 1`).
-/

open Language PDA Relation

/-! ## `DetLinear ⊆ FiniteTurnDPDA` and `DetLinear ⊂ DCF` (`[Nontrivial T]`) -/

section StrictDCF

public theorem is_FiniteTurnDPDA_of_is_DetLinear {T : Type} [Fintype T] {L : Language T}
    (h : is_DetLinear L) : is_FiniteTurnDPDA L :=
  ⟨1, is_DetLinear_iff_is_kTurnDPDA_one.mp h⟩

public theorem DetLinear_subclass_FiniteTurnDPDA {T : Type} [Fintype T] :
    (DetLinear : Set (Language T)) ⊆ FiniteTurnDPDA.Class :=
  fun _ h => is_FiniteTurnDPDA_of_is_DetLinear h

public theorem quotientNumerator_not_is_DetLinear :
    ¬ is_DetLinear quotientNumerator :=
  fun h => quotientNumerator_not_is_FiniteTurnDPDA (is_FiniteTurnDPDA_of_is_DetLinear h)

/-- Over `Bool`, `DetLinear ⊂ DCF`. -/
public theorem DetLinear_strict_subclass_DCF_bool :
    (DetLinear : Set (Language Bool)) ⊂ DCF :=
  ⟨DetLinear_subclass_DCF, fun hsub =>
    quotientNumerator_not_is_DetLinear (hsub DCFA2nBnPosStar.DCF_quotientNumerator)⟩

/-- Over any nontrivial finite alphabet, `DetLinear ⊂ DCF`. -/
public theorem DetLinear_strict_subclass_DCF {T : Type} [Fintype T] [Nontrivial T] :
    (DetLinear : Set (Language T)) ⊂ DCF :=
  ⟨DetLinear_subclass_DCF, fun hsub =>
    FiniteTurnDPDA_strict_subclass_DCF.2
      (fun _ hDCF => DetLinear_subclass_FiniteTurnDPDA (hsub hDCF))⟩

/-- Over any finite alphabet with at least `2` symbols, `DetLinear ⊂ DCF`. -/
public theorem DetLinear_strict_subclass_DCF_of_card {T : Type} [Fintype T]
    (hT : 2 ≤ Fintype.card T) : (DetLinear : Set (Language T)) ⊂ DCF := by
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact DetLinear_strict_subclass_DCF

end StrictDCF

/-! ## `anbncmdm` Is a `3`-Turn DPDA Language Separating `1-Turn DPDA` from `3-Turn DPDA` -/

section ThreeTurnSeparation

@[reducible]
private def anbncmdmPhase : DCFAnBnCmDm.State → ℕ
  | .start => 0
  | .readA => 0
  | .readB => 1
  | .between => 2
  | .readC => 2
  | .readD => 3
  | .done => 3

private theorem anbncmdmPhase_le_three (q : DCFAnBnCmDm.State) :
    anbncmdmPhase q ≤ 3 := by
  cases q <;> decide

private theorem anbncmdm_dpda_isSyntacticThreeTurn :
    DCFAnBnCmDm.dpda.IsSyntacticKTurn 3 := by
  intro w c hreach
  suffices hinv : DCFAnBnCmDm.dpda.ReachesWithTurns (anbncmdmPhase c.state)
      (anbncmdmPhase c.state % 2 == 0)
      ⟨DCFAnBnCmDm.dpda.initial_state, w, [DCFAnBnCmDm.dpda.start_symbol]⟩ c by
    exact ⟨anbncmdmPhase c.state, anbncmdmPhase_le_three c.state,
      anbncmdmPhase c.state % 2 == 0, hinv⟩
  induction hreach with
  | refl =>
      exact DPDA.ReachesWithTurns.refl _
  | @tail d e _ hstep ih =>
      rcases d with ⟨q, din, dstk⟩
      rcases e with ⟨p, ein, estk⟩
      cases dstk with
      | nil => simp [PDA.Reaches₁, PDA.step] at hstep
      | cons Z rest =>
          rcases PDA.reaches₁_push hstep with ⟨a, tail, p', β, rfl, he, hmem⟩ | ⟨p', β, he, hmem⟩
          · obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj he
            cases q <;> cases Z <;> simp only [DCFAnBnCmDm.dpda] at hmem
            all_goals repeat' split_ifs at hmem
            all_goals simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.turn.turn.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.turn.step_down hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_down hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.turn.step_down hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_down hstep (by simp)
          · obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj he
            cases q <;> cases Z <;> simp only [DCFAnBnCmDm.dpda] at hmem
            all_goals simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.turn.step_up hstep (by simp)
            · rcases hmem with ⟨rfl, rfl⟩
              dsimp only [anbncmdmPhase] at ih ⊢
              exact ih.step_down hstep (by simp)

/-- `{0ⁿ1ⁿ2ᵐ3ᵐ}` is accepted by a `3`-turn DPDA. -/
public theorem anbncmdm_is_kTurnDPDA_three : is_kTurnDPDA 3 anbncmdm :=
  ⟨_, _, inferInstance, inferInstance, DCFAnBnCmDm.dpda,
    anbncmdm_dpda_isSyntacticThreeTurn, DCFAnBnCmDm.dpda_accepts⟩

/-- `{0ⁿ1ⁿ2ᵐ3ᵐ}` is accepted by a finite-turn DPDA. -/
public theorem anbncmdm_is_FiniteTurnDPDA : is_FiniteTurnDPDA anbncmdm :=
  ⟨3, anbncmdm_is_kTurnDPDA_three⟩

/-- `{0ⁿ1ⁿ2ᵐ3ᵐ}` is not deterministic linear. -/
public theorem anbncmdm_not_is_DetLinear : ¬ is_DetLinear anbncmdm :=
  fun h => anbncmdm_not_is_Linear (is_DetLinear_imp_is_Linear h)

/-- `{0ⁿ1ⁿ2ᵐ3ᵐ}` is not accepted by any `1`-turn DPDA. -/
public theorem anbncmdm_not_is_kTurnDPDA_one : ¬ is_kTurnDPDA 1 anbncmdm :=
  fun h => anbncmdm_not_is_DetLinear (is_DetLinear_iff_is_kTurnDPDA_one.mpr h)

/-- Over any finite alphabet with at least `4` symbols, `1`-turn DPDAs form a strict subclass of
`3`-turn DPDAs: `kTurnDPDA.Class 1 ⊂ kTurnDPDA.Class 3`. -/
public theorem kTurnDPDA_one_strict_subclass_three {T : Type} [Fintype T]
    (hT : 4 ≤ Fintype.card T) :
    kTurnDPDA.Class (T := T) 1 ⊂ kTurnDPDA.Class 3 := by
  refine ⟨kTurnDPDA_subclass_mono (by omega), ?_⟩
  intro hsub
  have hle : Fintype.card (Fin 4) ≤ Fintype.card T := by simpa using hT
  let e : Fin 4 ↪ T :=
    (Fintype.equivFin (Fin 4)).toEmbedding.trans
      ((Fin.castLEEmb hle).trans (Fintype.equivFin T).symm.toEmbedding)
  have h3 : is_kTurnDPDA 3 (Language.map e anbncmdm) :=
    is_kTurnDPDA_map_injective e.injective anbncmdm_is_kTurnDPDA_three
  have h1 : is_kTurnDPDA 1 (Language.map e anbncmdm) := hsub h3
  exact anbncmdm_not_is_kTurnDPDA_one (is_kTurnDPDA_of_map_injective e.injective h1)

/-- Over any finite alphabet with at least `4` symbols, deterministic linear languages form a
strict subclass of finite-turn DPDA languages: `DetLinear ⊂ FiniteTurnDPDA.Class`. -/
public theorem DetLinear_strict_subclass_FiniteTurnDPDA {T : Type} [Fintype T]
    (hT : 4 ≤ Fintype.card T) :
    (DetLinear : Set (Language T)) ⊂ FiniteTurnDPDA.Class := by
  rw [DetLinear_eq_oneTurnDPDA]
  refine ⟨kTurnDPDA_subclass_FiniteTurnDPDA 1, fun hsub => ?_⟩
  exact (kTurnDPDA_one_strict_subclass_three hT).2
    (fun _ h3 => hsub (kTurnDPDA_subclass_FiniteTurnDPDA 3 h3))

end ThreeTurnSeparation

end
