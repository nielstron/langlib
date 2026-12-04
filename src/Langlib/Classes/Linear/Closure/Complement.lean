module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.Linear.Closure.Intersection
import Langlib.Classes.Linear.Closure.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # Linear languages are not closed under complement

By De Morgan's law `(L₁ᶜ + L₂ᶜ)ᶜ = L₁ ⊓ L₂`, closure under complement together with closure
under union (`Linear_closedUnderUnion`) would imply closure under intersection, contradicting
`Linear_not_closedUnderIntersection`.
-/

variable {T : Type}

private lemma compl_add_compl_eq_inf (L₁ L₂ : Language T) :
    (L₁ᶜ + L₂ᶜ)ᶜ = L₁ ⊓ L₂ := by
  ext w
  simp only [Language.add_def]
  change (¬ (w ∉ L₁ ∨ w ∉ L₂)) ↔ w ∈ L₁ ∧ w ∈ L₂
  tauto

/-- Linear languages are **not** closed under complement over any alphabet with at least
3 elements. -/
public theorem Linear_not_closedUnderComplement (e : Fin 3 ↪ T) :
    ¬ ClosedUnderComplement (@is_Linear T) := by
  intro hcomp
  apply Linear_not_closedUnderIntersection e
  intro L₁ L₂ h₁ h₂
  have hu := Linear_closedUnderUnion L₁ᶜ L₂ᶜ (hcomp L₁ h₁) (hcomp L₂ h₂)
  have hcc := hcomp (L₁ᶜ + L₂ᶜ) hu
  rwa [compl_add_compl_eq_inf] at hcc

/-- Over any alphabet with at least 3 elements, there exists a linear language whose complement
is not linear. -/
public theorem exists_Linear_compl_not_Linear (e : Fin 3 ↪ T) :
    ∃ L : Language T, is_Linear L ∧ ¬ is_Linear Lᶜ := by
  by_contra h
  push Not at h
  exact Linear_not_closedUnderComplement e h

/-- Linear languages are not closed under complement over any finite alphabet with at least
3 elements. -/
public theorem Linear_not_closedUnderComplement_of_card [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderComplement (@is_Linear T) :=
  Linear_not_closedUnderComplement
    ((Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding)

end
