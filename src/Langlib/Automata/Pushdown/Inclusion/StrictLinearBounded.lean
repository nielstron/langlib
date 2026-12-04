module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.Pushdown.Definition
public import Langlib.Automata.LinearBounded.Definition
import Langlib.Automata.Pushdown.Basics.FinalStateEmptyStack
import Langlib.Automata.Pushdown.Equivalence.ContextFree
import Langlib.Automata.LinearBounded.Equivalence.ContextSensitive
import Langlib.Classes.ContextFree.Inclusion.ContextSensitive
import Langlib.Classes.ContextFree.Inclusion.Indexed
import Langlib.Classes.Indexed.Inclusion.StrictContextSensitive
@[expose]
public section

/-! # Pushdown Automata Strictly Included in Linear Bounded Automata

Pushdown automata form a strict subclass of linear bounded automata (`PDA ⊊ LBA`),
mirroring `CF ⊊ CS` at the automaton level via `CF = PDA` and `CS = LBA`.

## Main results

- `PDA_subclass_LBA` — `PDA.Class ⊆ LBA`.
- `PDA_strict_subclass_LBA_of_card` — `PDA.Class ⊂ LBA` over finite alphabets with at least
  2 elements.
-/

open PDA

variable {T : Type} [Fintype T]

/-- Every PDA-recognizable language is recognized by a linear bounded automaton. -/
public theorem PDA_subclass_LBA [DecidableEq T] :
    (PDA.Class : Set (Language T)) ⊆ LBA := by
  rw [← CF_eq_PDA_Class, ← CS_eq_LBA]
  exact fun _ hL => is_CS_of_is_CF hL

/-- PDA-recognizable languages form a strict subclass of LBA-recognizable languages over
every finite alphabet with at least 2 elements. -/
public theorem PDA_strict_subclass_LBA_of_card (hT : 2 ≤ Fintype.card T) :
    haveI : DecidableEq T := Classical.decEq T
    (PDA.Class : Set (Language T)) ⊂ LBA := by
  let : DecidableEq T := Classical.decEq T
  rw [← CF_eq_PDA_Class, ← CS_eq_LBA]
  have hsub := Indexed_strict_subclass_CS hT
  exact ⟨CF_subclass_Indexed.trans hsub.1, fun h => hsub.2 (h.trans CF_subclass_Indexed)⟩

/-- Explicit `[DecidableEq T]` variant of `PDA_strict_subclass_LBA_of_card`. -/
public theorem PDA_strict_subclass_LBA [DecidableEq T] (hT : 2 ≤ Fintype.card T) :
    (PDA.Class : Set (Language T)) ⊂ LBA := by
  rw [← CF_eq_PDA_Class, ← CS_eq_LBA]
  have hsub := Indexed_strict_subclass_CS hT
  exact ⟨CF_subclass_Indexed.trans hsub.1, fun h => hsub.2 (h.trans CF_subclass_Indexed)⟩

/-- Final-state PDA languages form a strict subclass of LBA languages over every finite
alphabet with at least 2 elements. -/
public theorem PDA_FinalState_strict_subclass_LBA [DecidableEq T]
    (hT : 2 ≤ Fintype.card T) :
    (PDA.FinalStateClass : Set (Language T)) ⊂ LBA := by
  rw [PDA_FinalStateClass_eq_Class]
  exact PDA_strict_subclass_LBA hT

end
