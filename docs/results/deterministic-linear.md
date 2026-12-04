---
title: "Deterministic linear & finite-turn DPDAs"
description: "Formal Lean 4 proofs of deterministic linear grammars (Linear ∩ LR(k)), equivalence with 1-turn DPDAs, collapse to LR(1), and the deterministic finite-turn hierarchy."
parent: "Deterministic context-free"
nav_order: 4
---

# Deterministic linear grammars and finite-turn DPDAs

## Statement

Intersecting linear grammars with LR(`k`) grammars defines the class of **deterministic linear languages** (`grammar_det_linear_k`, `is_DetLinear`, `DetLinear`), which coincides over any finite alphabet with the languages recognized by **1-turn deterministic pushdown automata** (`is_kTurnDPDA 1`) and collapses in lookahead to `k = 1`:

- **0-turn DPDA = Regular:** `kTurnDPDA_zero_eq_RG` and `kTurnDPDA_zero_eq_DFA`.
- **1-turn DPDA = Deterministic Linear = Linear LR(1):** `DetLinear_eq_oneTurnDPDA` and `DetLinear_k_eq_DetLinear` (for `1 ≤ k`).
- **Closures:** `kTurnDPDA` (for every `k`), `FiniteTurnDPDA`, and `DetLinear` are closed under complement (`DetLinear_closedUnderComplement`, `kTurnDPDA_closedUnderComplement`), intersection with regular languages (`DetLinear_closedUnderIntersectionWithRegular`), and right quotient with regular languages (`DetLinear_closedUnderRightQuotientWithRegular`), while failing closure under union and intersection (`DetLinear_notClosedUnderUnion`, `DetLinear_notClosedUnderIntersection`).
- **Strict hierarchy:**
  - `RG_strict_subclass_DetLinear_of_card` (`2 ≤ Fintype.card T`).
  - `DetLinear_strict_subclass_Linear` (`3 ≤ Fintype.card T`).
  - `DetLinear_strict_subclass_FiniteTurnDPDA` and `FiniteTurnDPDA_strict_subclass_DCF_of_card` (`2 ≤ Fintype.card T`).

## Proof idea

**Single-step phase-stamping.** `DPDA.stampTurns` tracks turn count in `Q × Fin (k + 1)` and increments the phase counter inside the violating transition itself, adding zero `ε`-moves and preserving `DPDA.no_mixed` directly (`DPDA.stampTurns_isSyntacticKTurn`, `DPDA.stampTurns_acceptsByFinalState`). `DPDA.HasPhaseWitness` transports syntactic `k`-turn bounds across totalization, complementation, regular product, and stack-summary right-quotient (`KTurnRightQuotient.quotientDPDA`).

**Linear LR(`k`) ⇔ 1-turn DPDA.** In any linear grammar, every rightmost sentential form contains at most one nonterminal. Before the unique base reduction `B → m`, the canonical LR(`k`) parser only shifts (`up` phase); thereafter, the post-nonterminal suffix has bounded length `≤ maxRuleLen` and fits in finite control alongside its goto states, so every subsequent reduction pops `|u|` states without ever pushing again (`is_kTurnDPDA_one_of_isLinear_isLRk`). Conversely, given a normalized loop-free, first-final, single-pop, phase-stamped 1-turn DPDA, `DeterministicLinear.OneTurnToLR.peelGrammar` peels phase-1 moves from the right end into linear rules whose deterministic phase-1 transitions guarantee `CoreIsLRk 1` (`peelGrammar_isLinear`, `peelGrammar_isLR1`).

## Keywords / also known as

deterministic linear languages, 1-turn DPDA equals linear LR(1), deterministic finite-turn pushdown automata, linear LR(k) collapse to LR(1), DetLinear closed under complement Lean 4.

Formalized in Lean 4 with Mathlib, in [Langlib](https://github.com/nielstron/langlib).
