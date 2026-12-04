module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Core
public import Langlib.Automata.FiniteTurn.StampTurns
public import Langlib.Automata.FiniteTurn.FinalStateEmptyStack
public import Langlib.Automata.FiniteTurn.ZeroTurnRegular
@[expose]
public section

/-! # Finite-Turn Pushdown Automata (`k`-Turn and Finite-Turn PDAs)

This hub module re-exports the complete foundational theory of `k`-turn and
finite-turn pushdown automata (Ginsburg & Spanier, 1966):

- `PDA.ReachesWithTurns`, monotonicity, phase-aware transitivity, and equivalence
  of `PDA.Reaches` with `∃ k, PDA.ReachesWithTurns k true` (`Core.lean`)
- `PDA.acceptsByFinalStateWithTurns`, `PDA.acceptsByEmptyStackWithTurns`,
  `is_kTurnPDA`, `kTurnPDA.Class`, `is_FiniteTurnPDA`, `FiniteTurnPDA.Class` (`Core.lean`)
- `PDA.stampTurns` and `PDA.stampTurns_isSyntacticKTurn`: syntactic phase-stamping
  bridging semantic and syntactic `k`-turn acceptance (`StampTurns.lean`)
- Final-state and empty-stack equivalence for odd `k` (including `k = 1`) and
  for finite-turn PDAs (`FinalStateEmptyStack.lean`)
- `0`-turn PDAs recognize precisely the regular languages:
  `is_kTurnPDA_zero_iff_is_DFA` and `kTurnPDA_Class_zero_eq_RG` (`ZeroTurnRegular.lean`)
-/

end
