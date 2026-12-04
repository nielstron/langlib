module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.Pushdown.Inclusion.NestedStack
import Langlib.Automata.Pushdown.Basics.FinalStateEmptyStack
import Langlib.Automata.Pushdown.Equivalence.ContextFree
import Langlib.Automata.NestedStack.Basics.FinalStateEmptyStack
import Langlib.Automata.NestedStack.Equivalence.Indexed
import Langlib.Classes.ContextFree.Inclusion.StrictIndexed
@[expose]
public section

/-! # Pushdown Automata Strictly Included in Nested-Stack Automata

Pushdown automata form a strict subclass of one-way nested-stack automata over every
finite alphabet with at least 3 elements, transferring `CF ⊊ Indexed` along `CF = PDA`
and `Indexed = NSA`.

## Main results

- `PDA_strict_subclass_NSA_of_card` — `PDA.Class ⊂ NSA.Class`.
- `PDA_FinalState_strict_subclass_NSA_FinalState_of_card` — final-state counterpart.
-/

open PDA

variable {T : Type} [Fintype T]

/-- PDA-recognizable languages form a strict subclass of NSA-recognizable languages over
every finite alphabet with at least 3 elements. -/
public theorem PDA_strict_subclass_NSA_of_card (hT : 3 ≤ Fintype.card T) :
    (PDA.Class : Set (Language T)) ⊂ NSA.Class := by
  rw [← CF_eq_PDA_Class, ← Indexed_eq_NSA_Class]
  exact CF_strict_subclass_Indexed hT

/-- Final-state PDA languages form a strict subclass of final-state NSA languages over
every finite alphabet with at least 3 elements. -/
public theorem PDA_FinalState_strict_subclass_NSA_FinalState_of_card
    (hT : 3 ≤ Fintype.card T) :
    (PDA.FinalStateClass : Set (Language T)) ⊂ NSA.FinalStateClass := by
  rw [PDA_FinalStateClass_eq_Class, NSA_FinalStateClass_eq_Class]
  exact PDA_strict_subclass_NSA_of_card hT

end
