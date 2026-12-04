module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Regular.Definition
public import Langlib.Classes.Recursive.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Classes.Regular.Inclusion.ContextFree
import Langlib.Classes.ContextFree.Inclusion.Indexed
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursive
@[expose]
public section

/-! # Strict Inclusion: Regular ⊊ Recursive

Regular languages form a strict subclass of the recursive languages over every finite
alphabet with at least 1 element, upgrading the weak inclusion `RG ⊆ Recursive`.

The threshold `1 ≤ Fintype.card T` is optimal because over the empty alphabet there are
only two languages (`∅` and `{[]}`), both of which are regular and recursive.

## Main results

- `RG_strict_subclass_Recursive` — `RG ⊂ Recursive` over nonempty computably encoded
  finite alphabets.
- `RG_strict_subclass_Recursive_of_card` — `RG ⊂ Recursive` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T]

/-- Regular languages form a strict subclass of recursive languages over every nonempty
finite computably encoded alphabet. -/
public theorem RG_strict_subclass_Recursive [DecidableEq T] [Primcodable T] [Nonempty T] :
    (RG : Set (Language T)) ⊂ Recursive := by
  have hle : (RG : Set (Language T)) ⊆ CS :=
    RG_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_Recursive (T := T)
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

/-- Regular languages form a strict subclass of recursive languages over every finite
alphabet with at least 1 element. -/
public theorem RG_strict_subclass_Recursive_of_card (hT : 1 ≤ Fintype.card T) :
    (RG : Set (Language T)) ⊂ Recursive := by
  have hle : (RG : Set (Language T)) ⊆ CS :=
    RG_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_Recursive_of_card (T := T) hT
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

end
