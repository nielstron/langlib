module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.DeterministicLinear.Equivalence.OneTurnDPDA
public import Langlib.Automata.DeterministicFiniteTurn.Closure
public import Langlib.Examples.AbcPositive
import Langlib.Classes.DeterministicContextFree.Examples.AnBnCm
import Langlib.Classes.DeterministicContextFree.Examples.AnBmCm
import Langlib.Classes.DeterministicContextFree.Examples.AbcPositive
import Langlib.Classes.DeterministicContextFree.Closure.Star

@[expose]
public section

/-! # Closure and Non-Closure Properties of Deterministic Linear Languages

Using the equivalence `DetLinear = kTurnDPDA.Class 1` over finite alphabets together with the
turn-preserving DPDA constructions in `Langlib.Automata.DeterministicFiniteTurn.Closure`, we prove
that deterministic linear languages are:
- **Closed under complementation** (`DetLinear_closedUnderComplement`),
- **Closed under intersection with regular languages** (`DetLinear_closedUnderIntersectionWithRegular`),
- **Closed under right quotient by regular languages** (`DetLinear_closedUnderRightQuotientWithRegular`),
- **Closed under pullback and injective terminal maps** (`is_DetLinear_comap`,
  `is_DetLinear_map_injective`, `is_DetLinear_of_map_injective`),
- **Not closed under union or intersection** over any alphabet with at least `3` symbols
  (`DetLinear_notClosedUnderUnion`, `DetLinear_notClosedUnderIntersection`).
-/

open Language

/-! ## Positive Closure Properties -/

section PositiveClosures

/-- Deterministic linear languages over a finite alphabet are closed under complementation. -/
public theorem is_DetLinear_complement {T : Type} [Fintype T] {L : Language T}
    (hL : is_DetLinear L) : is_DetLinear Lᶜ :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_complement (is_DetLinear_iff_is_kTurnDPDA_one.mp hL))

public theorem DetLinear_closedUnderComplement {T : Type} [Fintype T] :
    ClosedUnderComplement (α := T) is_DetLinear :=
  fun _ hL => is_DetLinear_complement hL

/-- Deterministic linear languages over a finite alphabet are closed under intersection with
regular languages. -/
public theorem is_DetLinear_inter_regular {T : Type} [Fintype T] {L R : Language T}
    (hL : is_DetLinear L) (hR : R.IsRegular) : is_DetLinear (L ⊓ R) :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_inter_regular (is_DetLinear_iff_is_kTurnDPDA_one.mp hL) hR)

public theorem DetLinear_closedUnderIntersectionWithRegular {T : Type} [Fintype T] :
    ClosedUnderIntersectionWithRegular (α := T) is_DetLinear :=
  fun _ hL _ hR => is_DetLinear_inter_regular hL hR

/-- Deterministic linear languages over a finite alphabet are closed under right quotient by
regular languages. -/
public theorem is_DetLinear_rightQuotient_regular {T : Type} [Fintype T] {L R : Language T}
    (hL : is_DetLinear L) (hR : R.IsRegular) : is_DetLinear (Language.rightQuotient L R) :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_rightQuotient_regular (is_DetLinear_iff_is_kTurnDPDA_one.mp hL) hR)

public theorem DetLinear_closedUnderRightQuotientWithRegular {T : Type} [Fintype T] :
    ClosedUnderRightQuotientWithRegular (α := T) is_DetLinear :=
  fun _ hL _ hR => is_DetLinear_rightQuotient_regular hL hR

/-- Deterministic linear languages pull back along arbitrary letter-to-letter maps between finite
alphabets. -/
public theorem is_DetLinear_comap {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂]
    (f : T₁ → T₂) {L : Language T₂} (hL : is_DetLinear L) :
    is_DetLinear { w : List T₁ | w.map f ∈ L } :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_comap f (is_DetLinear_iff_is_kTurnDPDA_one.mp hL))

/-- Deterministic linear languages reflect along injective letter-to-letter maps between finite
alphabets. -/
public theorem is_DetLinear_of_map_injective {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂]
    {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_DetLinear (Language.map f L)) : is_DetLinear L :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_of_map_injective hf (is_DetLinear_iff_is_kTurnDPDA_one.mp hL))

/-- Deterministic linear languages are preserved under injective letter-to-letter maps from a
nonempty finite alphabet. -/
public theorem is_DetLinear_map_injective {T₁ T₂ : Type} [Nonempty T₁] [Fintype T₁] [Fintype T₂]
    {f : T₁ → T₂} (hf : Function.Injective f) {L : Language T₁}
    (hL : is_DetLinear L) : is_DetLinear (Language.map f L) :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr
    (is_kTurnDPDA_map_injective hf (is_DetLinear_iff_is_kTurnDPDA_one.mp hL))

end PositiveClosures

/-! ## `1`-Turn DPDA Witnesses over `Fin 3` and Non-Closure Under Union & Intersection -/

section NonClosures

private def eqAnyPhase : DCFLIntersection.EqAnyState → Option (Fin 2)
  | .start => some 0
  | .seenA => some 0
  | .onlyC => some 0
  | .seenB => some 1
  | .trailC => some 1

private theorem dpda_eq_any_hasPhaseWitness :
    DCFLIntersection.dpda_eq_any.HasPhaseWitness 1 eqAnyPhase where
  init := rfl
  step_valid := by
    rintro q p Z β (⟨a, htr⟩ | hε)
    · cases q <;> cases Z <;> dsimp only [DCFLIntersection.dpda_eq_any] at htr
      all_goals repeat' split_ifs at htr
      all_goals cases htr
      all_goals
        first
        | exact Or.inl ⟨rfl, by decide⟩
        | exact Or.inr (Or.inl ⟨1, rfl, rfl, by decide⟩)
    · cases q <;> cases Z <;> dsimp only [DCFLIntersection.dpda_eq_any] at hε
      all_goals cases hε
      all_goals exact Or.inl ⟨rfl, by decide⟩

private def anyEqPhase : DCFLIntersection.AnyEqState → Option (Fin 2)
  | .start => some 0
  | .seenB => some 0
  | .seenC => some 1
  | .matched => some 1

private theorem dpda_any_eq_hasPhaseWitness :
    DCFLIntersection.dpda_any_eq.HasPhaseWitness 1 anyEqPhase where
  init := rfl
  step_valid := by
    rintro q p Z β (⟨a, htr⟩ | hε)
    · cases q <;> cases Z <;> dsimp only [DCFLIntersection.dpda_any_eq] at htr
      all_goals repeat' split_ifs at htr
      all_goals cases htr
      all_goals
        first
        | exact Or.inl ⟨rfl, by decide⟩
        | exact Or.inr (Or.inl ⟨1, rfl, rfl, by decide⟩)
    · cases q <;> cases Z <;> dsimp only [DCFLIntersection.dpda_any_eq] at hε
      all_goals cases hε
      all_goals exact Or.inl ⟨rfl, by decide⟩

/-- `{aⁿbⁿcᵐ | n, m ≥ 0}` is accepted by a `1`-turn DPDA (hence deterministic linear). -/
public theorem is_kTurnDPDA_one_lang_eq_any : is_kTurnDPDA 1 lang_eq_any :=
  ⟨_, _, inferInstance, inferInstance, DCFLIntersection.dpda_eq_any,
    dpda_eq_any_hasPhaseWitness.isSyntacticKTurn, DCFLIntersection.dpda_eq_any_accepts⟩

/-- `{aⁿbᵐcᵐ | n, m ≥ 0}` is accepted by a `1`-turn DPDA (hence deterministic linear). -/
public theorem is_kTurnDPDA_one_lang_any_eq : is_kTurnDPDA 1 lang_any_eq :=
  ⟨_, _, inferInstance, inferInstance, DCFLIntersection.dpda_any_eq,
    dpda_any_eq_hasPhaseWitness.isSyntacticKTurn, DCFLIntersection.dpda_any_eq_accepts⟩

public theorem is_DetLinear_lang_eq_any : is_DetLinear lang_eq_any :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr is_kTurnDPDA_one_lang_eq_any

public theorem is_DetLinear_lang_any_eq : is_DetLinear lang_any_eq :=
  is_DetLinear_iff_is_kTurnDPDA_one.mpr is_kTurnDPDA_one_lang_any_eq

public theorem is_DetLinear_lang_eq_any_pos : is_DetLinear lang_eq_any_pos :=
  is_DetLinear_inter_regular is_DetLinear_lang_eq_any abcPositive_regular

public theorem is_DetLinear_lang_any_eq_pos : is_DetLinear lang_any_eq_pos :=
  is_DetLinear_inter_regular is_DetLinear_lang_any_eq abcPositive_regular

/-- `{aⁱbʲcᵏ | i, j, k ≥ 1 ∧ i ≠ j}` is deterministic linear. -/
public theorem is_DetLinear_lang_not_eq_any_pos : is_DetLinear lang_not_eq_any_pos :=
  is_DetLinear_inter_regular (is_DetLinear_complement is_DetLinear_lang_eq_any_pos)
    abcPositive_regular

/-- `{aⁱbʲcᵏ | i, j, k ≥ 1 ∧ j ≠ k}` is deterministic linear. -/
public theorem is_DetLinear_lang_not_any_eq_pos : is_DetLinear lang_not_any_eq_pos :=
  is_DetLinear_inter_regular (is_DetLinear_complement is_DetLinear_lang_any_eq_pos)
    abcPositive_regular

/-- The union `lang_not_eq_any_pos + lang_not_any_eq_pos` is not accepted by any DPDA, hence is
neither finite-turn DPDA nor deterministic linear. -/
public theorem not_is_FiniteTurnDPDA_not_pos_union :
    ¬ is_FiniteTurnDPDA (lang_not_eq_any_pos + lang_not_any_eq_pos) :=
  fun h => DCFStar.notDCF_not_pos_union (is_DPDA_of_is_FiniteTurnDPDA h)

public theorem not_is_DetLinear_not_pos_union :
    ¬ is_DetLinear (lang_not_eq_any_pos + lang_not_any_eq_pos) :=
  fun h => DCFStar.notDCF_not_pos_union (is_DetLinear_imp_is_DCF h)

private theorem language_map_add {α β : Type} (f : α → β) (L₁ L₂ : Language α) :
    Language.map f (L₁ + L₂) = Language.map f L₁ + Language.map f L₂ := by
  ext w
  constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

/-- Deterministic linear languages over `Fin 3` are not closed under union. -/
public theorem DetLinear_notClosedUnderUnion_fin3 :
    ¬ ClosedUnderUnion (α := Fin 3) is_DetLinear :=
  fun hclosed => not_is_DetLinear_not_pos_union
    (hclosed _ _ is_DetLinear_lang_not_eq_any_pos is_DetLinear_lang_not_any_eq_pos)

/-- Deterministic linear languages are not closed under union over any finite alphabet with at
least `3` symbols. -/
public theorem DetLinear_notClosedUnderUnion {T : Type} [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderUnion (α := T) is_DetLinear := by
  intro hclosed
  have hle : Fintype.card (Fin 3) ≤ Fintype.card T := by simpa using hT
  let e : Fin 3 ↪ T :=
    (Fintype.equivFin (Fin 3)).toEmbedding.trans
      ((Fin.castLEEmb hle).trans (Fintype.equivFin T).symm.toEmbedding)
  have h1 : is_DetLinear (Language.map e lang_not_eq_any_pos) :=
    is_DetLinear_map_injective e.injective is_DetLinear_lang_not_eq_any_pos
  have h2 : is_DetLinear (Language.map e lang_not_any_eq_pos) :=
    is_DetLinear_map_injective e.injective is_DetLinear_lang_not_any_eq_pos
  have hunion : is_DetLinear
      (Language.map e (lang_not_eq_any_pos + lang_not_any_eq_pos)) := by
    rw [language_map_add]
    exact hclosed _ _ h1 h2
  exact not_is_DetLinear_not_pos_union (is_DetLinear_of_map_injective e.injective hunion)

/-- Deterministic linear languages are not closed under intersection over any finite alphabet with
at least `3` symbols. -/
public theorem DetLinear_notClosedUnderIntersection {T : Type} [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderIntersection (α := T) is_DetLinear := by
  intro hInter
  apply DetLinear_notClosedUnderUnion hT
  intro L₁ L₂ h₁ h₂
  have hDeMorgan : L₁ + L₂ = (L₁ᶜ ⊓ L₂ᶜ)ᶜ := by
    ext w
    simp only [Language.add_def]
    change w ∈ L₁ ∨ w ∈ L₂ ↔ ¬ (w ∉ L₁ ∧ w ∉ L₂)
    tauto
  rw [hDeMorgan]
  exact is_DetLinear_complement
    (hInter L₁ᶜ L₂ᶜ (is_DetLinear_complement h₁) (is_DetLinear_complement h₂))

/-- Finite-turn DPDA languages are not closed under union over any finite alphabet with at least
`3` symbols. -/
public theorem FiniteTurnDPDA_notClosedUnderUnion {T : Type} [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderUnion (α := T) is_FiniteTurnDPDA := by
  intro hclosed
  have hle : Fintype.card (Fin 3) ≤ Fintype.card T := by simpa using hT
  let e : Fin 3 ↪ T :=
    (Fintype.equivFin (Fin 3)).toEmbedding.trans
      ((Fin.castLEEmb hle).trans (Fintype.equivFin T).symm.toEmbedding)
  have h1 : is_FiniteTurnDPDA (Language.map e lang_not_eq_any_pos) :=
    is_FiniteTurnDPDA_map_injective e.injective
      ⟨1, is_DetLinear_iff_is_kTurnDPDA_one.mp is_DetLinear_lang_not_eq_any_pos⟩
  have h2 : is_FiniteTurnDPDA (Language.map e lang_not_any_eq_pos) :=
    is_FiniteTurnDPDA_map_injective e.injective
      ⟨1, is_DetLinear_iff_is_kTurnDPDA_one.mp is_DetLinear_lang_not_any_eq_pos⟩
  have hunion : is_FiniteTurnDPDA
      (Language.map e (lang_not_eq_any_pos + lang_not_any_eq_pos)) := by
    rw [language_map_add]
    exact hclosed _ _ h1 h2
  exact not_is_FiniteTurnDPDA_not_pos_union
    (is_FiniteTurnDPDA_of_map_injective e.injective hunion)

/-- Finite-turn DPDA languages are not closed under intersection over any finite alphabet with at
least `3` symbols. -/
public theorem FiniteTurnDPDA_notClosedUnderIntersection {T : Type} [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderIntersection (α := T) is_FiniteTurnDPDA := by
  intro hInter
  apply FiniteTurnDPDA_notClosedUnderUnion hT
  intro L₁ L₂ h₁ h₂
  have hDeMorgan : L₁ + L₂ = (L₁ᶜ ⊓ L₂ᶜ)ᶜ := by
    ext w
    simp only [Language.add_def]
    change w ∈ L₁ ∨ w ∈ L₂ ↔ ¬ (w ∉ L₁ ∧ w ∉ L₂)
    tauto
  rw [hDeMorgan]
  exact is_FiniteTurnDPDA_complement
    (hInter L₁ᶜ L₂ᶜ (is_FiniteTurnDPDA_complement h₁) (is_FiniteTurnDPDA_complement h₂))

end NonClosures

end
