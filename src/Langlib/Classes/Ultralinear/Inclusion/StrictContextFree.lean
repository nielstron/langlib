module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Inclusion.ContextFree
public import Langlib.Classes.Ultralinear.Inclusion.QuotientNumeratorNotUltralinear
public import Langlib.Automata.FiniteTurn.Equivalence.Ultralinear
public import Langlib.Classes.ContextFree.Examples.A2nBnPosStar
public import Langlib.Classes.ContextFree.Closure.Bijection
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # `Ultralinear ⊊ Context-Free`

The language `quotientNumerator` (`{a^(2n) b^n | n ≥ 1}*` over `Bool`) is context-free
(`CF_quotientNumerator`) yet not ultralinear (`not_is_Ultralinear_quotientNumerator`).
Transporting along `Bool ↪ T` yields `Ultralinear ⊊ CF` (and `FiniteTurnPDA.Class ⊊ CF`)
over every finite alphabet with at least `2` elements.
-/

open Language

variable {T : Type}

/-- Along any embedding `Bool ↪ T`, `Language.map e quotientNumerator` is context-free. -/
public theorem map_quotientNumerator_is_CF (e : Bool ↪ T) :
    is_CF (Language.map e quotientNumerator) :=
  CF_of_map_CF e quotientNumerator CF_quotientNumerator

/-- `Ultralinear ⊊ CF` over any alphabet admitting `Bool ↪ T`. -/
public theorem Ultralinear_strict_subclass_CF_of_embedding (e : Bool ↪ T) :
    (Ultralinear : Set (Language T)) ⊂ (CF : Set (Language T)) := by
  refine ⟨Ultralinear_subclass_CF, fun hsub => ?_⟩
  exact map_quotientNumerator_not_is_Ultralinear e (hsub (map_quotientNumerator_is_CF e))

/-- `Ultralinear ⊊ CF` over every finite alphabet with at least `2` elements. -/
public theorem Ultralinear_strict_subclass_CF_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) :
    (Ultralinear : Set (Language T)) ⊂ (CF : Set (Language T)) := by
  let b2fin : Bool ↪ Fin 2 :=
    ⟨fun b => if b then 1 else 0, by intro a b h; cases a <;> cases b <;> simp at h ⊢⟩
  exact Ultralinear_strict_subclass_CF_of_embedding
    (b2fin.trans ((Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding))

/-- Finite-turn PDA languages form a strict subclass of context-free languages over every
finite alphabet with at least `2` elements. -/
public theorem FiniteTurnPDA_strict_subclass_CF_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) :
    (FiniteTurnPDA.Class : Set (Language T)) ⊂ (CF : Set (Language T)) := by
  rw [FiniteTurnPDA_Class_eq_Ultralinear]
  exact Ultralinear_strict_subclass_CF_of_card hT

end
