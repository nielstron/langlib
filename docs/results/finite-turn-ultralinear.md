---
title: "Finite-turn PDAs & ultralinear languages"
description: "Formal Lean 4 proofs of the finite-turn pushdown and Ginsburg–Spanier ultralinear hierarchy: 0-turn = regular, 1-turn = linear, finite-turn = ultralinear, and strict separations."
parent: "Linear"
nav_order: 4
---

# Finite-turn pushdown automata and ultralinear languages

## Statement

Restricting the number of stack-direction reversals (*turns*) of a pushdown automaton (`ReachesWithTurns`, `is_kTurnPDA`, `is_FiniteTurnPDA`) induces a hierarchy between the regular and context-free languages matching **Ginsburg & Spanier's (1966) ultralinear grammars** (`grammar_ultralinear`, `is_Ultralinear`):

- **0-turn PDA = Regular:** `kTurnPDA_Class_zero_eq_RG` and `kTurnPDA_Class_zero_eq_DFA`.
- **1-turn PDA = Linear:** `kTurnPDA_Class_one_eq_Linear` and `kTurnPDA_EmptyStackClass_one_eq_Linear` (final-state and empty-stack acceptance coincide for odd turn bounds via `is_kTurnPDA_emptyStack_iff_is_kTurnPDA_of_odd`).
- **Finite-turn PDA = Ultralinear:** `FiniteTurnPDA_Class_eq_Ultralinear` (`is_FiniteTurnPDA_iff_is_Ultralinear`).
- **Strict hierarchy & incomparability:**
  - `Linear_strict_subclass_Ultralinear_of_card` (`2 ≤ Fintype.card T`).
  - `Ultralinear_strict_subclass_CF_of_card` (`2 ≤ Fintype.card T`, via `not_is_Ultralinear_quotientNumerator`).
  - `Ultralinear_incomp_DCF_of_card` (`3 ≤ Fintype.card T`).

## Proof idea

**Phase-stamped turns.** `PDA.ReachesWithTurns` tracks active stack-height monotonicity (`up = true` for non-decreasing steps, `up = false` for non-increasing steps), absorbing height-preserving steps cleanly without plateau bookkeeping. `PDA.stampTurns` compiles semantic `k`-turn acceptance into a syntactic `k`-turn PDA over `Q × Fin (k + 1)` (`PDA.stampTurns_isSyntacticKTurn`, `PDA.stampTurns_acceptsByFinalState`). In a `0`-turn run, symbols below the top of stack are never exposed, collapsing the PDA to an NFA over `Q × S` (`nfaOfZeroTurnPDA`).

**Ultralinear grammars ⇔ finite-turn PDAs.** A context-free grammar has ultralinear rank `k` (`grammar_ultralinear_rank`) if nonterminals carry ranks in `Fin (k + 1)` such that every rule is either linear (`linear_output`) with non-increasing rank or strictly decreases rank across all RHS nonterminals (`UltralinearRank_zero_eq_Linear`). Forward (`pdaOfUltralinear`), induction on rank simulates each linear spine in one up-down turn around bounded-turn sub-computations of strictly smaller rank. Conversely (`grammarOfStampedBinaryPDA`), after binarizing pushes (`binarizePDA`) and phase-stamping, nonterminals over `(q₀, t₀), Z, (q₁, t₁)` have rank `t₁ - t₀`: any binary push `[Y₁, Y₂]` pops `Y₁` in an odd phase `t_mid > t₀`, giving strictly smaller rank on both children when `t_mid < t₁`, and right-peeling linear `peelStay` rules when `t_mid = t₁`.

**Strictness against CFL and DCFL.** Every `k`-ultralinear derivation decomposes its terminal yield into boundedly many contiguous spine halves (`ultralinear_segment_decomposition`). On sufficiently many blocks of `{0²ⁿ1ⁿ | n ≥ 1}*` (`quotientNumerator`), pigeonhole places an entire `0²ᴺ1ᴺ` block strictly inside a single spine half, where a repeated nonterminal within `0²ᴺ` pumps `0`s alone and breaks the `2 : 1` block invariant (`not_is_Ultralinear_quotientNumerator`).

## Keywords / also known as

finite-turn pushdown automata, 1-turn PDA equals linear languages, ultralinear grammars, Ginsburg Spanier ultralinear languages, k-turn PDA hierarchy Lean 4.

Formalized in Lean 4 with Mathlib, in [Langlib](https://github.com/nielstron/langlib).
