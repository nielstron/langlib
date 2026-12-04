---
title: "Parikh's theorem"
description: "A formal Lean 4 proof of Parikh's theorem: context-free languages have semilinear Parikh images (in Mathlib's Presburger sense) and are commutatively equivalent to regular languages."
parent: "Context-free"
nav_order: 7
---

# Parikh's theorem and semilinear sets

## Statement

For every context-free language `L` over an alphabet `T`, its **Parikh image** `L.parikhImage` (the set of letter-count vectors `parikhVector w : T → ℕ` for `w ∈ L`) is a **semilinear set** (`IsSemilinearSet` from Mathlib's Presburger library). Conversely, over any finite alphabet, every semilinear set is the Parikh image of a *regular* language — hence **every context-free language is commutatively (letter-)equivalent to a regular language**.

## In Lean

- `parikh_theorem` — for every context-free language `L` (`is_CF L`) over a finite alphabet, there exists a regular language `R` (`is_RG R`) with `L.ParikhEquiv R`.
- `isSemilinearSet_parikhImage_of_is_CF` — the Parikh image of any context-free language satisfies Mathlib's `IsSemilinearSet`, proved unconditionally without `[Fintype T]`.
- `isSemilinearSet_iff_exists_CF` and `isSemilinearSet_iff_exists_RG` — semilinear sets coincide with Parikh images of context-free languages and of regular languages.

## Proof idea

**Semilinear algebra.** Connecting directly to Mathlib's `IsLinearSet` and `IsSemilinearSet`, `isLinearSet_iff_exists_fin` characterizes linear sets via explicit `Fin k` combinations of periods, and `wordOfParikh` lifts each vector `v` over a finite alphabet to a canonical word with `parikhVector (wordOfParikh v) = v`, mapping each linear component `b +ᵥ closure P` to `{wordOfParikh b} * (∑ p ∈ P, {wordOfParikh p})*` (`exists_RG_parikhEquiv_of_isSemilinearSet`).

**CFL → semilinear (Goldstine's parse-tree proof).** Reducing `L \ {[]}` to Chomsky normal form (`ChomskyNormalFormGrammar.isSemilinearSet_parikhImage`), parse trees are stratified by the exact finite set `U` of nonterminals occurring in the tree (`treeNT`). If a tree realizing `U` (`|U| = m`) has height exceeding `m² + 1`, the bottom `m² + 1` nodes along a deepest path repeat some `A ∈ U` at least `m + 1` times, forming `m` pairwise disjoint `TreeContext` collars of bounded height `≤ m² + 1`. Choosing one witness node for each of the `m - 1` nonterminals in `U \ {A}`, pigeonhole guarantees at least one collar misses every witness, so excising it strictly decreases `treeSize` while preserving `treeNT = U`. Thus every `U`-tree decomposes into a bounded-height base tree (`treesOfMaxHeight`) plus finitely many bounded-height `A`-to-`A` pumpable collars (`contextsOfMaxHeight`), whose Parikh image is linear.

## Keywords / also known as

Parikh's theorem, semilinear sets, Presburger semilinear sets, commutative equivalence of CFLs and regular languages, Parikh vector, letter-equivalent languages, Goldstine proof of Parikh's theorem Lean 4.

Formalized in Lean 4 with Mathlib, in [Langlib](https://github.com/nielstron/langlib).
