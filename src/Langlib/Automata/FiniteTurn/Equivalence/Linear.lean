module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Definition
public import Langlib.Automata.FiniteTurn.Equivalence.GrammarToPDA
public import Langlib.Automata.FiniteTurn.Equivalence.PDAToGrammar
@[expose]
public section

/-! # `1`-Turn PDAs Recognize Precisely the Linear Languages

This file assembles the two directions between `1`-turn pushdown automata and
linear grammars (Ginsburg & Spanier, 1966):

- `is_Linear_of_is_kTurnPDA_one` (`PDAToGrammar.lean`): every `1`-turn PDA language is linear.
- `is_kTurnPDA_one_of_is_Linear` (`GrammarToPDA.lean`): every linear language over a finite
  alphabet is recognized by a `1`-turn PDA.

## Main results

- `is_kTurnPDA_one_iff_is_Linear`      — `is_kTurnPDA 1 L ↔ is_Linear L`
- `is_kTurnPDA_emptyStack_one_iff_is_Linear` — `is_kTurnPDA_emptyStack 1 L ↔ is_Linear L`
- `kTurnPDA_Class_one_eq_Linear`       — `kTurnPDA.Class 1 = Linear`
-/

section LinearEquivalence

variable {T : Type} [Fintype T]

/-- Over a finite alphabet, a language is recognized by a `1`-turn PDA (by final state)
if and only if it is linear. -/
public theorem is_kTurnPDA_one_iff_is_Linear {L : Language T} :
    is_kTurnPDA 1 L ↔ is_Linear L :=
  ⟨is_Linear_of_is_kTurnPDA_one, is_kTurnPDA_one_of_is_Linear⟩

/-- Over a finite alphabet, a language is recognized by a `1`-turn PDA by empty stack
if and only if it is linear. -/
public theorem is_kTurnPDA_emptyStack_one_iff_is_Linear {L : Language T} :
    is_kTurnPDA_emptyStack 1 L ↔ is_Linear L := by
  rw [is_kTurnPDA_emptyStack_one_iff, is_kTurnPDA_one_iff_is_Linear]

/-- The class of `1`-turn PDA languages coincides with `Linear` over a finite alphabet. -/
public theorem kTurnPDA_Class_one_eq_Linear :
    (kTurnPDA.Class 1 : Set (Language T)) = Linear := by
  ext L
  exact is_kTurnPDA_one_iff_is_Linear

/-- The class of `1`-turn empty-stack PDA languages coincides with `Linear` over a
finite alphabet. -/
public theorem kTurnPDA_EmptyStackClass_one_eq_Linear :
    (kTurnPDA.EmptyStackClass 1 : Set (Language T)) = Linear := by
  rw [kTurnPDA_EmptyStackClass_one_eq_Class_one, kTurnPDA_Class_one_eq_Linear]

end LinearEquivalence

end
