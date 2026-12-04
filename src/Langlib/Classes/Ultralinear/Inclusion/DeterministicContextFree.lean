module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Inclusion.QuotientNumeratorNotUltralinear
public import Langlib.Automata.FiniteTurn.Equivalence.Ultralinear
public import Langlib.Classes.DeterministicContextFree.Closure.Bijection
public import Langlib.Classes.DeterministicContextFree.Closure.Star
public import Langlib.Classes.DeterministicContextFree.Examples.A2nBnPosStar
public import Langlib.Classes.Linear.Examples.AbcPositive
public import Mathlib.Order.Comparable
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # Ultralinear and Deterministic Context-Free Languages Are Incomparable

Two separating witnesses establish `IncompRel (· ⊆ ·) Ultralinear DCF` over every finite
alphabet with at least `3` elements:

1. `lang_not_eq_any_pos + lang_not_any_eq_pos` over `Fin 3` is linear (`notEqUnion_is_Linear`),
   hence ultralinear, but not deterministic context-free (`DCFStar.notDCF_not_pos_union`).
2. `quotientNumerator` (`{a^(2n) b^n | n ≥ 1}*`) over `Bool` is deterministic context-free
   (`DCFA2nBnPosStar.DCF_quotientNumerator`), but not ultralinear
   (`not_is_Ultralinear_quotientNumerator`).
-/

open Language

variable {T : Type}

/-- `Ultralinear` and `DCF` are incomparable over every finite alphabet with at least
`3` elements. -/
public theorem Ultralinear_incomp_DCF_of_card [Fintype T]
    (hT : 3 ≤ Fintype.card T) :
    IncompRel (· ⊆ ·) (Ultralinear : Set (Language T))
      (DCF : Set (Language T)) := by
  let e3 : Fin 3 ↪ T :=
    (Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding
  let b2fin : Bool ↪ Fin 2 :=
    ⟨fun b => if b then 1 else 0, by intro a b h; cases a <;> cases b <;> simp at h ⊢⟩
  let e2 : Bool ↪ T :=
    b2fin.trans
      ((Fin.castLEEmb (by omega : 2 ≤ Fintype.card T)).trans
        (Fintype.equivFin T).symm.toEmbedding)
  constructor
  · intro hsub
    have hUL : is_Ultralinear
        (Language.map e3 (lang_not_eq_any_pos + lang_not_any_eq_pos)) :=
      is_Ultralinear_map (is_Linear_imp_is_Ultralinear notEqUnion_is_Linear) e3
    have hDCF : is_DCF
        (Language.map e3 (lang_not_eq_any_pos + lang_not_any_eq_pos)) :=
      hsub hUL
    exact DCFStar.notDCF_not_pos_union
      (DCF_of_map_injective_DCF_rev e3.injective
        (lang_not_eq_any_pos + lang_not_any_eq_pos) hDCF)
  · intro hsub
    have hDCF : is_DCF (Language.map e2 quotientNumerator) :=
      DCF_of_map_injective_DCF e2.injective quotientNumerator
        DCFA2nBnPosStar.DCF_quotientNumerator
    exact map_quotientNumerator_not_is_Ultralinear e2 (hsub hDCF)

/-- `Ultralinear` and `DPDA.Class` are incomparable over every finite alphabet with at least
`3` elements. -/
public theorem Ultralinear_incomp_DPDA_of_card [Fintype T]
    (hT : 3 ≤ Fintype.card T) :
    IncompRel (· ⊆ ·) (Ultralinear : Set (Language T))
      (DPDA.Class : Set (Language T)) :=
  Ultralinear_incomp_DCF_of_card hT

/-- `FiniteTurnPDA.Class` and `DCF` are incomparable over every finite alphabet with at least
`3` elements. -/
public theorem FiniteTurnPDA_incomp_DCF_of_card [Fintype T]
    (hT : 3 ≤ Fintype.card T) :
    IncompRel (· ⊆ ·) (FiniteTurnPDA.Class : Set (Language T))
      (DCF : Set (Language T)) := by
  rw [FiniteTurnPDA_Class_eq_Ultralinear]
  exact Ultralinear_incomp_DCF_of_card hT

end
