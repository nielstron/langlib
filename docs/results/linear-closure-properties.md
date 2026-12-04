---
title: "Linear closure properties"
description: "Formal Lean 4 proofs of the full 13-operation closure and non-closure profile of linear languages."
parent: "Linear"
nav_order: 3
---

# Closure properties of linear languages

## Statement

Linear languages (`is_Linear`) form a **semi-trio** (closed under homomorphisms, inverse homomorphisms, and intersection with regular languages, as well as union, reversal, and right quotient with regular languages), while failing closure under concatenation, Kleene star, intersection, complement, substitution, and general right quotient.

## In Lean

**Positive closures:**
- `Linear_closedUnderUnion` — union (`is_Linear`).
- `Linear_closedUnderReverse` — reversal (`is_Linear_reverse`).
- `Linear_closedUnderHomomorphism` and `Linear_closedUnderEpsFreeHomomorphism` — string homomorphisms (`is_Linear_homomorphicImage`).
- `Linear_closedUnderIntersectionWithRegular` — intersection with regular languages (`is_Linear_inter_isRegular`).
- `Linear_closedUnderInverseHomomorphism` — inverse homomorphisms (`is_Linear_inverseHomomorphicImage`).
- `Linear_closedUnderRightQuotientWithRegular` — right quotient by regular languages (`is_Linear_rightQuotient_isRegular`, yielding `is_Linear_prefixLang`).

**Negative closures:**
- `Linear_not_closedUnderConcatenation_of_card` — concatenation fails (`4 ≤ Fintype.card T`).
- `Linear_not_closedUnderKleeneStar_of_card` — Kleene star fails (`2 ≤ Fintype.card T`, via `anbn_kstar_not_is_Linear`).
- `Linear_not_closedUnderIntersection_of_card` — intersection fails (`3 ≤ Fintype.card T`, via `lang_eq_any_is_Linear` and `lang_any_eq_is_Linear`).
- `Linear_not_closedUnderComplement_of_card` — complement fails (`3 ≤ Fintype.card T`, by De Morgan from union and non-closure under intersection).
- `Linear_not_closedUnderSubstitution` — substitution fails (`exists_Linear_subst_not_Linear`).
- `Linear_not_closedUnderRightQuotient_of_card` — right quotient by a linear language fails (`2 ≤ Fintype.card T`).

## Keywords / also known as

linear language closure properties, linear CFL closure table, linear languages closed under homomorphism, linear languages not closed under Kleene star, semi-AFL, full trio Lean 4.

Formalized in Lean 4 with Mathlib, in [Langlib](https://github.com/nielstron/langlib).
