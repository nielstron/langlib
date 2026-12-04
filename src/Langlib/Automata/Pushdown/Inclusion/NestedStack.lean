module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.Pushdown.Definition
public import Langlib.Automata.NestedStack.Definition
import Langlib.Automata.Pushdown.Basics.FinalStateEmptyStack
import Langlib.Automata.Pushdown.Equivalence.ContextFree
import Langlib.Automata.NestedStack.Basics.FinalStateEmptyStack
import Langlib.Automata.NestedStack.Equivalence.Indexed
import Langlib.Classes.ContextFree.Inclusion.Indexed
@[expose]
public section

/-! # Pushdown Automata Included in Nested-Stack Automata

Every language recognized by a pushdown automaton (under empty-stack or final-state
acceptance) is recognized by a one-way nested-stack automaton.

## Main results

- `is_NSA_of_is_PDA` — pointwise inclusion `is_PDA L → is_NSA L`.
- `is_NSA_finalState_of_is_PDA_finalState` — final-state counterpart.
- `PDA_subclass_NSA` — `PDA.Class ⊆ NSA.Class`.
- `PDA_FinalState_subclass_NSA_FinalState` — `PDA.FinalStateClass ⊆ NSA.FinalStateClass`.
-/

open PDA

variable {T : Type} [Fintype T]

/-- Every empty-stack PDA language is recognized by a nested-stack automaton. -/
public theorem is_NSA_of_is_PDA {L : Language T} (hL : is_PDA L) : is_NSA L :=
  is_NSA_iff_is_Indexed.mpr (is_Indexed_of_is_CF (is_CF_of_is_PDA hL))

/-- Every final-state PDA language is recognized by a final-state nested-stack automaton. -/
public theorem is_NSA_finalState_of_is_PDA_finalState {L : Language T}
    (hL : is_PDA_finalState L) : is_NSA_finalState L :=
  is_NSA_finalState_iff_is_NSA.mpr
    (is_NSA_of_is_PDA (is_PDA_finalState_iff_is_PDA.mp hL))

/-- The class of PDA-recognizable languages is included in the class of NSA-recognizable
languages. -/
public theorem PDA_subclass_NSA :
    (PDA.Class : Set (Language T)) ⊆ NSA.Class :=
  fun _ hL => is_NSA_of_is_PDA hL

/-- Final-state PDA languages are included in final-state NSA languages. -/
public theorem PDA_FinalState_subclass_NSA_FinalState :
    (PDA.FinalStateClass : Set (Language T)) ⊆ NSA.FinalStateClass :=
  fun _ hL => is_NSA_finalState_of_is_PDA_finalState hL

end
