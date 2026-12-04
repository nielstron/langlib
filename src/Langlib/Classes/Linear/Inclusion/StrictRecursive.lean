module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Classes.Recursive.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Classes.Linear.Inclusion.ContextFree
import Langlib.Classes.ContextFree.Inclusion.Recursive
import Langlib.Classes.ContextFree.Inclusion.Indexed
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursive
@[expose]
public section

/-! # Strict Inclusion: Linear ⊊ Recursive

Linear languages form a strict subclass of the recursive languages over every finite
alphabet with at least 1 element.

## Main results

- `is_Recursive_of_is_Linear` — pointwise inclusion `is_Linear L → is_Recursive L`.
- `Linear_subclass_Recursive` — `Linear ⊆ Recursive`.
- `Linear_strict_subclass_Recursive` — `Linear ⊂ Recursive` over nonempty computably
  encoded finite alphabets.
- `Linear_strict_subclass_Recursive_of_card` — `Linear ⊂ Recursive` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T]

/-- Every linear language over a finite computably encoded alphabet is recursive. -/
public theorem is_Recursive_of_is_Linear [DecidableEq T] [Primcodable T]
    {L : Language T} (hL : is_Linear L) : is_Recursive L :=
  is_Recursive_of_is_CF (is_CF_of_is_Linear hL)

/-- Linear languages are included in the recursive languages. -/
public theorem Linear_subclass_Recursive [DecidableEq T] [Primcodable T] :
    (Linear : Set (Language T)) ⊆ Recursive :=
  fun _ hL => is_Recursive_of_is_Linear hL

/-- Linear languages form a strict subclass of recursive languages over every nonempty
finite computably encoded alphabet. -/
public theorem Linear_strict_subclass_Recursive
    [DecidableEq T] [Primcodable T] [Nonempty T] :
    (Linear : Set (Language T)) ⊂ Recursive := by
  have hle : (Linear : Set (Language T)) ⊆ CS :=
    Linear_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_Recursive (T := T)
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

/-- Linear languages form a strict subclass of recursive languages over every finite
alphabet with at least 1 element. -/
public theorem Linear_strict_subclass_Recursive_of_card (hT : 1 ≤ Fintype.card T) :
    (Linear : Set (Language T)) ⊂ Recursive := by
  have hle : (Linear : Set (Language T)) ⊆ CS :=
    Linear_subclass_CF.trans (CF_subclass_Indexed.trans Indexed_subclass_CS)
  have hsub := CS_strict_subclass_Recursive_of_card (T := T) hT
  exact ⟨hle.trans hsub.1, fun h => hsub.2 (h.trans hle)⟩

end
