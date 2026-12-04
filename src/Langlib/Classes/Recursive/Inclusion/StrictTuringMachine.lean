module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Recursive.Definition
public import Langlib.Automata.Turing.Definition
import Langlib.Automata.Turing.Equivalence.RecursivelyEnumerable
import Langlib.Classes.Recursive.Inclusion.RecursivelyEnumerable
import Langlib.Classes.Recursive.Inclusion.StrictRecursivelyEnumerable
@[expose]
public section

/-! # Recursive Languages Strictly Included in Turing-Recognizable Languages

Always-halting TM0 deciders (`Recursive`) recognize a strict subclass of general
Turing-recognizable languages (`TM`) over every finite alphabet with at least 1 element,
stating the automaton-column counterpart of `Recursive ⊊ RE` directly for `TM`.

## Main results

- `Recursive_subclass_TM` — `Recursive ⊆ TM`.
- `Recursive_strict_subclass_TM_of_nonempty` — `Recursive ⊂ TM` over nonempty finite
  alphabets.
- `Recursive_strict_subclass_TM_of_card` — `Recursive ⊂ TM` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T]

/-- Every recursive language is Turing-recognizable. -/
public theorem Recursive_subclass_TM [DecidableEq T] :
    (Recursive : Set (Language T)) ⊆ TM := by
  rw [TM_eq_RE]
  exact Recursive_subset_RE

/-- Recursive languages form a strict subclass of Turing-recognizable languages over every
nonempty finite alphabet. -/
public theorem Recursive_strict_subclass_TM_of_nonempty [DecidableEq T] [Nonempty T] :
    (Recursive : Set (Language T)) ⊂ TM := by
  rw [TM_eq_RE]
  exact Recursive_strict_subclass_RE_of_nonempty

/-- Recursive languages form a strict subclass of Turing-recognizable languages over every
finite alphabet with at least 1 element. -/
public theorem Recursive_strict_subclass_TM_of_card (hT : 1 ≤ Fintype.card T) :
    (Recursive : Set (Language T)) ⊂ TM := by
  let : DecidableEq T := Classical.decEq T
  rw [TM_eq_RE]
  exact Recursive_strict_subclass_RE_of_card hT

end
