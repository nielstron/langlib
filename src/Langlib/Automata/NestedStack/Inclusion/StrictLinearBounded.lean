module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.NestedStack.Inclusion.LinearBounded
import Langlib.Automata.NestedStack.Basics.FinalStateEmptyStack
import Langlib.Automata.NestedStack.Equivalence.Indexed
import Langlib.Automata.LinearBounded.Equivalence.ContextSensitive
import Langlib.Classes.Indexed.Inclusion.StrictContextSensitive
@[expose]
public section

/-! # Nested-Stack Automata Strictly Included in Linear Bounded Automata

One-way nested-stack automata form a strict subclass of linear bounded automata over every
finite alphabet with at least 2 elements (`NSA ⊊ LBA`), transferring `Indexed ⊊ CS` along
`Indexed = NSA` and `CS = LBA`.

## Main results

- `NSA_strict_subclass_LBA_of_card` — `NSA.Class ⊂ LBA`.
- `NSA_FinalState_strict_subclass_LBA_of_card` — `NSA.FinalStateClass ⊂ LBA`.
-/

variable {T : Type} [Fintype T] [DecidableEq T]

/-- NSA-recognizable languages form a strict subclass of LBA-recognizable languages over
every finite alphabet with at least 2 elements. -/
public theorem NSA_strict_subclass_LBA_of_card (hT : 2 ≤ Fintype.card T) :
    (NSA.Class : Set (Language T)) ⊂ LBA := by
  rw [← Indexed_eq_NSA_Class, ← CS_eq_LBA]
  exact Indexed_strict_subclass_CS hT

/-- Final-state NSA languages form a strict subclass of LBA languages over every finite
alphabet with at least 2 elements. -/
public theorem NSA_FinalState_strict_subclass_LBA_of_card (hT : 2 ≤ Fintype.card T) :
    (NSA.FinalStateClass : Set (Language T)) ⊂ LBA := by
  rw [NSA_FinalStateClass_eq_Class]
  exact NSA_strict_subclass_LBA_of_card hT

end
