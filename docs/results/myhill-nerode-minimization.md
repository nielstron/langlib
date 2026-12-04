---
title: "Myhill–Nerode & DFA minimization"
description: "A formal Lean 4 proof of the full Myhill–Nerode theorem, constructive quotient DFA minimization, state-count optimality, and uniqueness of minimal DFAs up to unique isomorphism."
parent: "Regular"
nav_order: 4
---

# Myhill–Nerode theorem and DFA minimization

## Statement

A language `L` is regular if and only if its **Nerode congruence** `x ≈ y ↔ ∀ z, x ++ z ∈ L ↔ y ++ z ∈ L` has finitely many equivalence classes, and if and only if `L` is saturated by *some* right-invariant equivalence relation of finite index. Moreover, every DFA can be constructively minimized by restricting to reachable states and quotienting by state indistinguishability, achieving the optimal state count and producing a minimal DFA that is **unique up to unique isomorphism**.

## In Lean

- `myhill_nerode_rg_dfa_tfae` — equivalence between `is_RG`, `is_DFA`, `Language.IsRegular`, finiteness of `Language.NerodeEquiv`, and existence of a finite-index `IsRightInvariantSetoid` satisfying `RespectsLanguage`.
- `DFA.minimize` — computable quotient minimization of any `DFA`, with `DFA.accepts_minimize` and `DFA.minimize_isMinimal`.
- `DFA.card_range_leftQuotient_le_fintypeCard` and `DFA.card_range_leftQuotient_eq_fintypeCard_iff_isMinimal` — lower bound on state count and exact minimality characterization.
- `DFA.IsMinimal.uniqueIso` — any two minimal DFAs recognizing the same language admit a unique `DFA.Iso`.

## Proof idea

**Nerode congruence.** `Language.quotientNerodeEquivEquivRangeLeftQuotient` identifies the quotient by `Language.NerodeEquiv` with the range of left quotients `L.leftQuotient`. Any right-invariant equivalence relation respecting `L` refines `Language.NerodeEquiv` (`IsRightInvariantSetoid.le_nerodeEquiv`), so finite index transfers down to `Language.NerodeEquiv`.

**Minimization and uniqueness.** `DFA.Accessible` requires `M.eval` to be surjective and `DFA.Reduced` requires `M.acceptsFrom` to be injective (`DFA.IsMinimal`). For the canonical left-quotient automaton `L.toDFA`, both hold directly (`Language.toDFA_isMinimal`). Given any minimal `M`, composing `M.acceptsFrom` with the canonical bijection onto reachable left quotients yields an isomorphism `DFA.IsMinimal.isoToDFA`, and accessibility forces at most one homomorphism (`DFA.IsMinimal.subsingleton_iso`), giving `DFA.IsMinimal.uniqueIso`. Restricting an arbitrary `M` to `DFA.ReachableState` and quotienting by `DFA.IndistinguishableSetoid` constructs `DFA.minimize`.

## Keywords / also known as

Myhill-Nerode theorem, Nerode congruence, DFA minimization, minimal deterministic finite automaton, unique minimal DFA isomorphism, state complexity lower bound.

Formalized in Lean 4 with Mathlib, in [Langlib](https://github.com/nielstron/langlib).
