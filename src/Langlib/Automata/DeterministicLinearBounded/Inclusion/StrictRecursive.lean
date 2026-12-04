module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.DeterministicLinearBounded.Definition
public import Langlib.Classes.Recursive.Definition
public import Langlib.Automata.Turing.Definition
public import Mathlib.Computability.Primrec.Basic
import Langlib.Automata.DeterministicLinearBounded.Inclusion.LinearBounded
import Langlib.Automata.LinearBounded.Inclusion.Recursive
import Langlib.Automata.LinearBounded.Inclusion.StrictTuringMachine
@[expose]
public section

/-! # Deterministic LBA Strict Inclusions in Recursive and Turing Machine Languages

Even though `DLBA ⇔? LBA` is Kuroda's open LBA problem, composing `DLBA ⊆ LBA` with the
strict inclusions `LBA ⊊ Recursive` and `LBA ⊊ TM` establishes unconditionally that
deterministic LBA languages form a strict subclass of both the recursive languages and the
Turing-recognizable languages over every finite alphabet with at least 1 element.

## Main results

- `DLBA_subclass_Recursive` — `DLBA ⊆ Recursive`.
- `DLBA_strict_subclass_Recursive` — `DLBA ⊂ Recursive` over nonempty computably encoded
  finite alphabets.
- `DLBA_strict_subclass_Recursive_of_card` — `DLBA ⊂ Recursive` for `1 ≤ Fintype.card T`.
- `DLBA_subclass_TM` — `DLBA ⊆ TM`.
- `DLBA_strict_subclass_TM_of_card` — `DLBA ⊂ TM` for `1 ≤ Fintype.card T`.
-/

variable {T : Type} [Fintype T] [DecidableEq T]

/-- Every deterministic LBA language is recursive. -/
public theorem DLBA_subclass_Recursive [Primcodable T] :
    (DLBA : Set (Language T)) ⊆ Recursive :=
  Set.Subset.trans DLBA_subset_LBA LBA_subset_Recursive

/-- Deterministic LBA languages form a strict subclass of recursive languages over every
nonempty finite computably encoded alphabet. -/
public theorem DLBA_strict_subclass_Recursive [Primcodable T] [Nonempty T] :
    (DLBA : Set (Language T)) ⊂ Recursive :=
  ⟨DLBA_subset_LBA.trans LBA_strict_subclass_Recursive.1,
    fun h => LBA_strict_subclass_Recursive.2 (h.trans DLBA_subset_LBA)⟩

/-- Deterministic LBA languages form a strict subclass of recursive languages over every
finite alphabet with at least 1 element. -/
public theorem DLBA_strict_subclass_Recursive_of_card (hT : 1 ≤ Fintype.card T) :
    (DLBA : Set (Language T)) ⊂ Recursive := by
  have hsub := LBA_strict_subclass_Recursive_of_card (T := T) hT
  exact ⟨DLBA_subset_LBA.trans hsub.1, fun h => hsub.2 (h.trans DLBA_subset_LBA)⟩

/-- Every deterministic LBA language is Turing-recognizable. -/
public theorem DLBA_subclass_TM :
    (DLBA : Set (Language T)) ⊆ TM :=
  Set.Subset.trans DLBA_subset_LBA LBA_subclass_TM

/-- Deterministic LBA languages form a strict subclass of Turing-recognizable languages
over every finite alphabet with at least 1 element. -/
public theorem DLBA_strict_subclass_TM_of_card (hT : 1 ≤ Fintype.card T) :
    (DLBA : Set (Language T)) ⊂ TM := by
  have hsub := LBA_strict_subclass_TM_of_card (T := T) hT
  exact ⟨DLBA_subset_LBA.trans hsub.1, fun h => hsub.2 (h.trans DLBA_subset_LBA)⟩

end
