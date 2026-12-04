module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.LinearBounded.Definition
public import Langlib.Automata.Turing.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Automata.LinearBounded.Equivalence.ContextSensitive
import Langlib.Automata.Turing.Equivalence.RecursivelyEnumerable
import Langlib.Classes.ContextSensitive.Inclusion.RecursivelyEnumerable
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursivelyEnumerable
@[expose]
public section

/-! # Linear Bounded Automata Strictly Included in Turing Machines

Linear bounded automata form a strict subclass of Turing machines (`LBA ⊊ TM`) over every
finite alphabet with at least 1 element, transferring `CS ⊊ RE` along `CS = LBA` and
`TM = RE`.

## Main results

- `LBA_subclass_TM` — `LBA ⊆ TM`.
- `LBA_strict_subclass_TM_of_nonempty` — `LBA ⊂ TM` over nonempty computably encoded
  finite alphabets.
- `LBA_strict_subclass_TM_of_card` — `LBA ⊂ TM` over finite alphabets with `1 ≤ card T`.
-/

variable {T : Type} [Fintype T] [DecidableEq T]

/-- Every LBA-recognizable language is recognized by a Turing machine. -/
public theorem LBA_subclass_TM :
    (LBA : Set (Language T)) ⊆ TM := by
  rw [← CS_eq_LBA, TM_eq_RE]
  exact CS_subclass_RE

/-- LBA languages form a strict subclass of TM languages over every nonempty finite,
computably encoded alphabet. -/
public theorem LBA_strict_subclass_TM_of_nonempty [Primcodable T] [Nonempty T] :
    (LBA : Set (Language T)) ⊂ TM := by
  rw [← CS_eq_LBA, TM_eq_RE]
  exact CS_strict_subclass_RE_of_nonempty

/-- LBA languages form a strict subclass of TM languages over every finite alphabet with
at least 1 element. -/
public theorem LBA_strict_subclass_TM_of_card (hT : 1 ≤ Fintype.card T) :
    (LBA : Set (Language T)) ⊂ TM := by
  rw [← CS_eq_LBA, TM_eq_RE]
  exact CS_strict_subclass_RE_of_card hT

end
