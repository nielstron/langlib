module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Classes.RecursivelyEnumerable.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Classes.Linear.Inclusion.ContextFree
import Langlib.Classes.ContextFree.Inclusion.Indexed
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursivelyEnumerable
@[expose]
public section

/-! # Strict Inclusion: Linear ⊊ Recursively Enumerable

Linear languages form a strict subclass of the recursively enumerable languages over every
finite alphabet with at least 1 element, upgrading `Linear ⊆ RE`.

## Main results

- `Linear_strict_subclass_RE_of_nonempty` — `Linear ⊂ RE` over nonempty computably encoded
  finite alphabets.
- `Linear_strict_subclass_RE_of_card` — `Linear ⊂ RE` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T]

/-- Linear languages form a strict subclass of recursively enumerable languages over every
nonempty finite computably encoded alphabet. -/
public theorem Linear_strict_subclass_RE_of_nonempty
    [DecidableEq T] [Primcodable T] [Nonempty T] :
    (Linear : Set (Language T)) ⊂ RE := by
  have hle : (Linear : Set (Language T)) ⊆ CS :=
    Linear_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_RE_of_nonempty (T := T)
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

/-- Linear languages form a strict subclass of recursively enumerable languages over every
finite alphabet with at least 1 element. -/
public theorem Linear_strict_subclass_RE_of_card (hT : 1 ≤ Fintype.card T) :
    (Linear : Set (Language T)) ⊂ RE := by
  have hle : (Linear : Set (Language T)) ⊆ CS :=
    Linear_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_RE_of_card (T := T) hT
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

end
