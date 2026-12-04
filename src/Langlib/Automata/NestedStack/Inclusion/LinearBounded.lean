module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.NestedStack.Definition
public import Langlib.Automata.LinearBounded.Definition
import Langlib.Automata.NestedStack.Basics.FinalStateEmptyStack
import Langlib.Automata.NestedStack.Equivalence.Indexed
import Langlib.Automata.LinearBounded.Equivalence.ContextSensitive
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
@[expose]
public section

/-! # Nested-Stack Automata Included in Linear Bounded Automata

Every language recognized by a one-way nested-stack automaton is recognized by a linear
bounded automaton (`NSA ⊆ LBA`), combining Aho's characterization `Indexed = NSA` with
`Indexed ⊆ CS` and `CS = LBA`.

## Main results

- `is_LBA_of_is_NSA` — pointwise inclusion `is_NSA L → is_LBA L`.
- `NSA_subclass_LBA` — `NSA.Class ⊆ LBA`.
- `NSA_FinalState_subclass_LBA` — `NSA.FinalStateClass ⊆ LBA`.
-/

variable {T : Type} [Fintype T] [DecidableEq T]

/-- Every empty-stack NSA language is recognized by an endmarker LBA. -/
public theorem is_LBA_of_is_NSA {L : Language T} (hL : is_NSA L) : is_LBA L :=
  CS_subset_LBA (is_CS_of_is_Indexed (is_NSA_iff_is_Indexed.mp hL))

/-- Every final-state NSA language is recognized by an endmarker LBA. -/
public theorem is_LBA_of_is_NSA_finalState {L : Language T}
    (hL : is_NSA_finalState L) : is_LBA L :=
  is_LBA_of_is_NSA (is_NSA_finalState_iff_is_NSA.mp hL)

/-- Nested-stack automaton languages are included in LBA languages. -/
public theorem NSA_subclass_LBA :
    (NSA.Class : Set (Language T)) ⊆ LBA :=
  fun _ hL => is_LBA_of_is_NSA hL

/-- Final-state nested-stack automaton languages are included in LBA languages. -/
public theorem NSA_FinalState_subclass_LBA :
    (NSA.FinalStateClass : Set (Language T)) ⊆ LBA :=
  fun _ hL => is_LBA_of_is_NSA_finalState hL

end
