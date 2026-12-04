module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Definition
public import Langlib.Classes.Recursive.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Classes.ContextFree.Inclusion.Indexed
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursive
@[expose]
public section

/-! # Strict Inclusion: Context-Free ⊊ Recursive

Context-free languages form a strict subclass of the recursive languages over every finite
alphabet with at least 1 element, upgrading the weak inclusion `CF ⊆ Recursive`.

The threshold `1 ≤ Fintype.card T` is optimal because over an empty alphabet `CF` and
`Recursive` coincide.

## Main results

- `CF_strict_subclass_Recursive` — `CF ⊂ Recursive` over nonempty computably encoded
  finite alphabets.
- `CF_strict_subclass_Recursive_of_card` — `CF ⊂ Recursive` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T]

/-- Context-free languages form a strict subclass of recursive languages over every
nonempty finite computably encoded alphabet. -/
public theorem CF_strict_subclass_Recursive
    [DecidableEq T] [Primcodable T] [Nonempty T] :
    (CF : Set (Language T)) ⊂ Recursive := by
  have hle : (CF : Set (Language T)) ⊆ CS :=
    CF_subclass_Indexed.trans Indexed_subclass_CS
  have hsub := CS_strict_subclass_Recursive (T := T)
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

/-- Context-free languages form a strict subclass of recursive languages over every finite
alphabet with at least 1 element. -/
public theorem CF_strict_subclass_Recursive_of_card (hT : 1 ≤ Fintype.card T) :
    (CF : Set (Language T)) ⊂ Recursive := by
  have hle : (CF : Set (Language T)) ⊆ CS :=
    CF_subclass_Indexed.trans Indexed_subclass_CS
  have hsub := CS_strict_subclass_Recursive_of_card (T := T) hT
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

end
