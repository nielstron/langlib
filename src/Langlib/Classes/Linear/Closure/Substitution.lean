module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.Linear.Basics.Map
import Langlib.Classes.Linear.Examples.AnBn
import Langlib.Classes.Linear.Examples.AnBnCmDm
import Langlib.Classes.Linear.Examples.SingletonWord
import Langlib.Utilities.LanguageOperations
@[expose]
public section

/-! # Linear languages are not closed under substitution

Substituting `false ↦ {0ⁿ1ⁿ}` and `true ↦ {2ᵐ3ᵐ}` into the singleton linear language
`{[false, true]}` yields `{0ⁿ1ⁿ2ᵐ3ᵐ}` (`anbncmdm`), which is not linear. Hence linear
languages are not closed under finite-alphabet substitution.
-/

open Language

private def substWitnessFn : Bool → Language (Fin 4)
  | false => Language.map f4 anbn
  | true => Language.map g4 anbn

private lemma substWitnessFn_is_Linear (b : Bool) : is_Linear (substWitnessFn b) := by
  cases b
  · exact is_Linear_map anbn_is_Linear f4
  · exact is_Linear_map anbn_is_Linear g4

private lemma pair_is_Linear : is_Linear ({[false, true]} : Language Bool) :=
  singletonWordLanguage_is_Linear [false, true]

private lemma subst_pair_witness_eq_anbncmdm :
    ({[false, true]} : Language Bool).subst substWitnessFn = anbncmdm := by
  rw [Language.subst_pair_eq_mul]
  rfl

/-- There exist a linear language over `Bool` and linear languages over `Fin 4` whose
substitution is not linear. -/
public theorem exists_Linear_subst_not_Linear :
    ∃ (L : Language Bool) (f : Bool → Language (Fin 4)),
      is_Linear L ∧ (∀ a, is_Linear (f a)) ∧ ¬ is_Linear (L.subst f) :=
  ⟨{[false, true]}, substWitnessFn, pair_is_Linear, substWitnessFn_is_Linear,
    fun h => anbncmdm_not_is_Linear (subst_pair_witness_eq_anbncmdm ▸ h)⟩

/-- Linear languages are **not** closed under substitution. -/
public theorem Linear_not_closedUnderSubstitution :
    ¬ ClosedUnderSubstitution is_Linear := by
  intro hclosed
  exact anbncmdm_not_is_Linear
    (subst_pair_witness_eq_anbncmdm ▸
      hclosed ({[false, true]} : Language Bool) substWitnessFn
        pair_is_Linear substWitnessFn_is_Linear)

end
