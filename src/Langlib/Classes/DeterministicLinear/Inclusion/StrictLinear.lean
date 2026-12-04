module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.DeterministicLinear.Closure.Closure
public import Langlib.Classes.Linear.Definition
import Langlib.Classes.Linear.Examples.AbcPositive
import Langlib.Classes.Linear.Basics.Map

@[expose]
public section

/-! # Deterministic Linear Languages Are Strictly Contained in Linear Languages

Every deterministic linear grammar is linear (`DetLinear ⊆ Linear`). Conversely, over any finite
alphabet with at least `3` symbols, the positive unequal-block language
`lang_not_eq_any_pos + lang_not_any_eq_pos = {aⁱbʲcᵏ | i, j, k ≥ 1 ∧ (i ≠ j ∨ j ≠ k)}`
is linear (`notEqUnion_is_Linear`) while not being deterministic context-free
(`DCFStar.notDCF_not_pos_union`), hence not deterministic linear (`DetLinear ⊂ Linear`).
-/

open Language

/-- Over `Fin 3`, deterministic linear languages form a strict subclass of linear languages. -/
public theorem DetLinear_strict_subclass_Linear_fin3 :
    (DetLinear : Set (Language (Fin 3))) ⊂ Linear := by
  refine ⟨DetLinear_subclass_Linear, ?_⟩
  intro hsub
  exact not_is_DetLinear_not_pos_union (hsub notEqUnion_is_Linear)

/-- Over any finite alphabet with at least `3` symbols, `DetLinear ⊂ Linear`. -/
public theorem DetLinear_strict_subclass_Linear {T : Type} [Fintype T]
    (hT : 3 ≤ Fintype.card T) : (DetLinear : Set (Language T)) ⊂ Linear := by
  refine ⟨DetLinear_subclass_Linear, ?_⟩
  intro hsub
  have hle : Fintype.card (Fin 3) ≤ Fintype.card T := by simpa using hT
  let e : Fin 3 ↪ T :=
    (Fintype.equivFin (Fin 3)).toEmbedding.trans
      ((Fin.castLEEmb hle).trans (Fintype.equivFin T).symm.toEmbedding)
  have hLin : is_Linear (Language.map e (lang_not_eq_any_pos + lang_not_any_eq_pos)) :=
    is_Linear_map notEqUnion_is_Linear e
  have hDet : is_DetLinear (Language.map e (lang_not_eq_any_pos + lang_not_any_eq_pos)) :=
    hsub hLin
  exact not_is_DetLinear_not_pos_union (is_DetLinear_of_map_injective e.injective hDet)

end
