module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Indexed.Definition
public import Langlib.Classes.Recursive.Definition
public import Langlib.Classes.RecursivelyEnumerable.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Classes.Indexed.Inclusion.ContextSensitive
import Langlib.Classes.ContextSensitive.Inclusion.Recursive
import Langlib.Classes.ContextSensitive.Inclusion.RecursivelyEnumerable
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursive
import Langlib.Classes.ContextSensitive.Inclusion.StrictRecursivelyEnumerable
@[expose]
public section

/-! # Strict Inclusions: Indexed ⊊ Recursive and Indexed ⊊ RE

Indexed languages form a strict subclass of both the recursive languages and the
recursively enumerable languages over every finite alphabet with at least 1 element.

## Main results

- `is_Recursive_of_is_Indexed` — pointwise inclusion `is_Indexed L → is_Recursive L`.
- `Indexed_subclass_Recursive` — `Indexed ⊆ Recursive`.
- `Indexed_strict_subclass_Recursive` — `Indexed ⊂ Recursive` over nonempty computably
  encoded finite alphabets.
- `Indexed_strict_subclass_Recursive_of_card` — `Indexed ⊂ Recursive` for `1 ≤ Fintype.card T`.
- `Indexed_subclass_RE` — `Indexed ⊆ RE`.
- `Indexed_strict_subclass_RE_of_card` — `Indexed ⊂ RE` for `1 ≤ Fintype.card T`.
-/

variable {T : Type}

/-- Every indexed language is recursively enumerable. -/
public theorem is_RE_of_is_Indexed {L : Language T} (hL : is_Indexed L) : is_RE L :=
  CS_subclass_RE (is_CS_of_is_Indexed hL)

/-- Indexed languages are included in the recursively enumerable languages. -/
public theorem Indexed_subclass_RE :
    (Indexed : Set (Language T)) ⊆ RE :=
  fun _ hL => is_RE_of_is_Indexed hL

section FiniteAlphabet

variable [Fintype T]

/-- Every indexed language over a finite computably encoded alphabet is recursive. -/
public theorem is_Recursive_of_is_Indexed [DecidableEq T] [Primcodable T]
    {L : Language T} (hL : is_Indexed L) : is_Recursive L :=
  is_Recursive_of_is_CS (is_CS_of_is_Indexed hL)

/-- Indexed languages are included in the recursive languages. -/
public theorem Indexed_subclass_Recursive [DecidableEq T] [Primcodable T] :
    (Indexed : Set (Language T)) ⊆ Recursive :=
  fun _ hL => is_Recursive_of_is_Indexed hL

/-- Indexed languages form a strict subclass of recursive languages over every nonempty
finite computably encoded alphabet. -/
public theorem Indexed_strict_subclass_Recursive
    [DecidableEq T] [Primcodable T] [Nonempty T] :
    (Indexed : Set (Language T)) ⊂ Recursive := by
  have hsub := CS_strict_subclass_Recursive (T := T)
  exact ⟨Indexed_subclass_CS.trans hsub.1, fun h => hsub.2 (h.trans Indexed_subclass_CS)⟩

/-- Indexed languages form a strict subclass of recursive languages over every finite
alphabet with at least 1 element. -/
public theorem Indexed_strict_subclass_Recursive_of_card (hT : 1 ≤ Fintype.card T) :
    (Indexed : Set (Language T)) ⊂ Recursive := by
  have hsub := CS_strict_subclass_Recursive_of_card (T := T) hT
  exact ⟨Indexed_subclass_CS.trans hsub.1, fun h => hsub.2 (h.trans Indexed_subclass_CS)⟩

/-- Indexed languages form a strict subclass of recursively enumerable languages over
every finite alphabet with at least 1 element. -/
public theorem Indexed_strict_subclass_RE_of_card (hT : 1 ≤ Fintype.card T) :
    (Indexed : Set (Language T)) ⊂ RE := by
  have hsub := CS_strict_subclass_RE_of_card (T := T) hT
  exact ⟨Indexed_subclass_CS.trans hsub.1, fun h => hsub.2 (h.trans Indexed_subclass_CS)⟩

end FiniteAlphabet

end
