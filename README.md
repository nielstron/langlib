<p align="center">
  <img src="docs/logo.svg" alt="Langlib logo" width="160">
  <h1>Langlib</h1>
</p>

[![CI](https://github.com/nielstron/langlib/actions/workflows/build.yml/badge.svg)](https://github.com/nielstron/langlib/actions/workflows/build.yml)

`Langlib` is a Lean 4 library of formalized results from formal language theory, defining and relating various grammars, language classes, and automata across the Chomsky hierarchy and beyond.

📖 **Documentation:** [overview](https://nielstron.github.io/langlib/) · [API reference](https://nielstron.github.io/langlib/api/)


## Proof overview
The goal of this library is to encapsulate some core results of the (extended) Chomsky hierarchy: inclusions, closures and decidability.
The following gives a rough overview over the contents in highly condensed form.

The tables contain standard results. `🔗` indicates that this repository contains a corresponding definition or proof file (possibly for a weaker variant of the result, e.g. ⊊ vs. ⊆ and ⇔ vs. ⇒).
More detailed results and developed tooling (e.g., Pumping lemmas, Totalizations) can be found in the [documentation](https://nielstron.github.io/langlib/).

### Hierarchy And Equivalences

Each class of the (extended) hierarchy is charaterized as grammar or automaton (or both, and variants thereof). We show (strict) inclusions of the classes and equivalences between different characterizations.

In an inclusion row, a link is attached only when the cited file states a theorem
explicitly for the language or presentation classes displayed in that column. The
proof may use established equivalences. Parenthesized `⊆` links record a proved
weaker inclusion when the displayed strict result is not yet formalized for those
classes.

| Class Name | Grammar | Relation | Automaton |
| --- | --- | --- | --- |
| Regular | Regular (Left-regular [🔗](src/Langlib/Grammars/LeftRegular/Definition.lean) ⇔[🔗](src/Langlib/Grammars/LeftRegular/Equivalence/RightRegular.lean) Right-regular [🔗](src/Langlib/Grammars/RightRegular/Definition.lean)) | ⇔ [🔗](src/Langlib/Automata/FiniteState/Equivalence/Regular.lean)| Finite Automata [🔗](src/Langlib/Automata/FiniteState/Definition.lean) (NFA ⇔ [🔗](src/Langlib/Automata/FiniteState/Equivalence/Determinization.lean) DFA) |
| | ⊊ [🔗](src/Langlib/Classes/Regular/Inclusion/StrictLR.lean) |  | ⊊ [🔗](src/Langlib/Automata/FiniteState/Inclusion/StrictDeterministicPushdown.lean) |
| Deterministic context-free | LR(k) [🔗](src/Langlib/Grammars/LR/Definition.lean) | ⇔ [🔗](src/Langlib/Grammars/LR/Equivalence.lean) | Deterministic Pushdown Automata [🔗](src/Langlib/Automata/DeterministicPushdown/Definition.lean) |
| | ⊊ [🔗](src/Langlib/Grammars/LR/Inclusion/StrictContextFree.lean) |  | ⊊ [🔗](src/Langlib/Automata/DeterministicPushdown/Inclusion/StrictPushdown.lean) |
| Context-free | Context-free [🔗](src/Langlib/Grammars/ContextFree/Definition.lean) | ⇔ [🔗](src/Langlib/Automata/Pushdown/Equivalence/ContextFree.lean) | Pushdown Automata [🔗](src/Langlib/Automata/Pushdown/Definition.lean) (Final State ⇔ [🔗](src/Langlib/Automata/Pushdown/Basics/FinalStateEmptyStack.lean) Empty Stack) |
| | ⊊ [🔗](src/Langlib/Classes/ContextFree/Inclusion/StrictIndexed.lean) (⊊ CS [🔗](src/Langlib/Classes/ContextFree/Inclusion/StrictContextSensitive.lean))|  | ⊊ |
| Indexed | Indexed [🔗](src/Langlib/Grammars/Indexed/Definition.lean) | ⇔ [🔗](src/Langlib/Automata/NestedStack/Equivalence/Indexed.lean) | Nested Stack Automata [🔗](src/Langlib/Automata/NestedStack/Definition.lean) (Final State ⇔ [🔗](src/Langlib/Automata/NestedStack/Basics/FinalStateEmptyStack.lean) Empty Stack) |
| | ⊊ [🔗](src/Langlib/Classes/Indexed/Inclusion/StrictContextSensitive.lean) |  | ⊊ |
| Context-sensitive | Context-sensitive [🔗](src/Langlib/Grammars/ContextSensitive/Definition.lean) (Non-erasing ⇔ [🔗](src/Langlib/Grammars/NonContracting/Equivalence/ContextSensitiveGeneral.lean) Non-contracting [🔗](src/Langlib/Grammars/NonContracting/Definition.lean)) | ⇔ [🔗](src/Langlib/Automata/LinearBounded/Equivalence/ContextSensitive.lean) | Linear Bounded Automaton [🔗](src/Langlib/Automata/LinearBounded/Definition.lean) (DLBA [🔗](src/Langlib/Automata/DeterministicLinearBounded/Definition.lean) ⇔? NLBA (⊆ [🔗](src/Langlib/Automata/DeterministicLinearBounded/Inclusion/LinearBounded.lean))) |
|  |  |  | ⊊ [🔗](src/Langlib/Automata/LinearBounded/Inclusion/Recursive.lean) |
| Recursive |  ⊊ [🔗](src/Langlib/Classes/ContextSensitive/Inclusion/StrictRecursivelyEnumerable.lean) (⊆ [🔗](src/Langlib/Classes/ContextSensitive/Inclusion/RecursivelyEnumerable.lean)) | | Turing-machines with halting deciders [🔗](src/Langlib/Classes/Recursive/Definition.lean) |
|  |  |  | ⊊ [🔗](src/Langlib/Classes/Recursive/Inclusion/StrictRecursivelyEnumerable.lean)  |
| Recursively Enumerable | Unrestricted [🔗](src/Langlib/Grammars/Unrestricted/Definition.lean) | ⇔ [🔗](src/Langlib/Automata/Turing/Equivalence/RecursivelyEnumerable.lean) | Turing-machines [🔗](src/Langlib/Automata/Turing/Definition.lean) |

The strict inclusion Indexed ⊊ CS is formalized for finite alphabets with at least 2
elements. The underlying inclusion Indexed ⊆ CS
[🔗](src/Langlib/Classes/Indexed/Inclusion/ContextSensitive.lean) holds over every
terminal type.

All headline strict-inclusion theorems quantify over an arbitrary finite terminal
alphabet: at least 2 elements for RG ⊊ Linear, RG ⊊ DCF, and Indexed ⊊ CS;
at least 3 elements for DCF ⊊ CF and CF ⊊ Indexed; at least 4 elements for
Linear ⊊ CF; and at least 1 element for CS ⊊ Recursive and Recursive ⊊ RE.
Linear and DPDA-recognizable languages are
[incomparable](src/Langlib/Classes/Linear/Inclusion/DeterministicContextFree.lean)
over every finite alphabet with at least 4 elements.

**Additional results**

- Context Free Languages ⇔ [🔗](src/Langlib/Grammars/ContextFree/MathlibCFG.lean) Mathlib's `IsContextFree`.
- Regular ⊊ [🔗](src/Langlib/Classes/Regular/Inclusion/StrictLinear.lean) Linear ⊊ [🔗](src/Langlib/Classes/Ultralinear/Inclusion/StrictUltralinear.lean) Ultralinear [🔗](src/Langlib/Classes/Ultralinear/Definition.lean) ⊊ [🔗](src/Langlib/Classes/Ultralinear/Inclusion/StrictContextFree.lean) Context-free
- 0-turn PDA ⇔ [🔗](src/Langlib/Automata/FiniteTurn/ZeroTurnRegular.lean) Regular, 1-turn PDA ⇔ [🔗](src/Langlib/Automata/FiniteTurn/Equivalence/Linear.lean) Linear, and Finite-turn PDA [🔗](src/Langlib/Automata/FiniteTurn/Definition.lean) ⇔ [🔗](src/Langlib/Automata/FiniteTurn/Equivalence/Ultralinear.lean) Ultralinear
- Linear and DPDA-recognizable languages are incomparable [🔗](src/Langlib/Classes/Linear/Inclusion/DeterministicContextFree.lean), and Ultralinear and DPDA-recognizable languages are incomparable [🔗](src/Langlib/Classes/Ultralinear/Inclusion/DeterministicContextFree.lean).
- Regular ⊆ [🔗](src/Langlib/Classes/Regular/Inclusion/Recursive.lean) Recursive.
- Context-free ⊆ [🔗](src/Langlib/Classes/ContextFree/Inclusion/Recursive.lean) Recursive.

### Closure

We define abstract closure predicates (`ClosedUnderUnion`, `ClosedUnderHomomorphism`, etc.) for uniform proofs in [🔗](src/Langlib/Utilities/ClosurePredicates.lean).

| Operation | Regular | Linear | DCFL | CFL | IND | CSL | Recursive | RE |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Union | Yes [🔗](src/Langlib/Classes/Regular/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/Union.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Union.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Union.lean) |
| Intersection | Yes [🔗](src/Langlib/Classes/Regular/Closure/Intersection.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Intersection.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Intersection.lean) | No [🔗](src/Langlib/Classes/ContextFree/Closure/Intersection.lean) | No [🔗](src/Langlib/Classes/Indexed/Closure/Intersection.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Intersection.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Intersection.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Intersection.lean) |
| Complement | Yes [🔗](src/Langlib/Classes/Regular/Closure/Complement.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Complement.lean) | Yes [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Complement.lean) | No [🔗](src/Langlib/Classes/ContextFree/Closure/Complement.lean) | No [🔗](src/Langlib/Classes/Indexed/Closure/Complement.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Complement.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Complement.lean) | No [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Complement.lean) |
| Concatenation | Yes [🔗](src/Langlib/Classes/Regular/Closure/Concatenation.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Concatenation.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Concatenation.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Concatenation.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Concatenation.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Concatenation.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Concatenation.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Concatenation.lean) |
| Kleene star | Yes [🔗](src/Langlib/Classes/Regular/Closure/Star.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Star.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Star.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Star.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Star.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Star.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Star.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Star.lean) |
| (String) homomorphism | Yes [🔗](src/Langlib/Classes/Regular/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/Homomorphism.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Homomorphism.lean) | No [🔗](src/Langlib/Classes/ContextSensitive/Closure/Homomorphism.lean) | No [🔗](src/Langlib/Classes/Recursive/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Homomorphism.lean) |
| `ε`-free (string) homomorphism | Yes [🔗](src/Langlib/Classes/Regular/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/Homomorphism.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Homomorphism.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/EpsFreeHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/EpsFreeHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Homomorphism.lean) |
| Substitution | Yes [🔗](src/Langlib/Classes/Regular/Closure/Substitution.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Substitution.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Substitution.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Substitution.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Substitution.lean) | No [🔗](src/Langlib/Classes/ContextSensitive/Closure/Substitution.lean) | No [🔗](src/Langlib/Classes/Recursive/Closure/Substitution.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Substitution.lean) |
| Inverse homomorphism | Yes [🔗](src/Langlib/Classes/Regular/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/InverseHomomorphism.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/InverseHomomorphism.lean) |
| Reverse | Yes [🔗](src/Langlib/Classes/Regular/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/Reverse.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/Reverse.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Reverse.lean) |
| Intersection with a regular language | Yes [🔗](src/Langlib/Classes/Regular/Closure/Intersection.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/IntersectionRegular.lean) | Yes [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/IntersectionRegular.lean)| Yes [🔗](src/Langlib/Classes/ContextFree/Closure/IntersectionRegular.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/IntersectionRegular.lean) | Yes [🔗](src/Langlib/Classes/ContextSensitive/Closure/IntersectionRegular.lean) | Yes [🔗](src/Langlib/Classes/Recursive/Closure/IntersectionRegular.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Intersection.lean) |
| Right quotient | Yes [🔗](src/Langlib/Classes/Regular/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/Linear/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/ContextFree/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/Indexed/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/ContextSensitive/Closure/Quotient.lean) | No [🔗](src/Langlib/Classes/Recursive/Closure/Quotient.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Quotient.lean) |
| Right quotient with a regular language | Yes [🔗](src/Langlib/Classes/Regular/Closure/Quotient.lean) | Yes [🔗](src/Langlib/Classes/Linear/Closure/QuotientRegular.lean) | Yes [🔗](src/Langlib/Classes/DeterministicContextFree/Closure/QuotientRegular.lean) | Yes [🔗](src/Langlib/Classes/ContextFree/Closure/Quotient.lean) | Yes [🔗](src/Langlib/Classes/Indexed/Closure/QuotientRegular.lean) | No [🔗](src/Langlib/Classes/ContextSensitive/Closure/QuotientRegular.lean) | No [🔗](src/Langlib/Classes/Recursive/Closure/QuotientRegular.lean) | Yes [🔗](src/Langlib/Classes/RecursivelyEnumerable/Closure/Quotient.lean) |

For a negative closure entry, `No` means that closure fails over some finite
alphabet; it does not claim failure over every alphabet.  The linked files expose
embedding/cardinality variants (for example, `_of_embedding` and `_of_card`) giving
the proved sufficient alphabet-size bounds.  Positive entries are stated uniformly
over the finite alphabet assumptions required by their definitions.


Additional DCFL results:

- [Union with a regular language](src/Langlib/Classes/DeterministicContextFree/Closure/UnionRegular.lean)
- [Deterministic linear grammars (`Linear ∩ LR(k)`) ⇔ 1-turn DPDAs](src/Langlib/Classes/DeterministicLinear/Equivalence/OneTurnDPDA.lean)
- [Deterministic finite-turn DPDAs (`k`-turn & finite-turn) ⊊ DCFL](src/Langlib/Classes/DeterministicLinear/Inclusion/FiniteTurnStrictDCF.lean)

Additional CFL results:

- [Terminal bijections](src/Langlib/Classes/ContextFree/Closure/Bijection.lean)
- [Terminal permutations](src/Langlib/Classes/ContextFree/Closure/Permutation.lean)
- [Prefix](src/Langlib/Classes/ContextFree/Closure/Prefix.lean)
- [Suffix](src/Langlib/Classes/ContextFree/Closure/Suffix.lean)
- [2-Greibach normal form](src/Langlib/Classes/ContextFree/NormalForms/GreibachNormalForm.lean)
- [Chomsky–Schützenberger representation theorem](src/Langlib/Classes/ContextFree/Structure/ChomskySchuetzenberger.lean)

Additional CSL results:

- [Terminal bijections](src/Langlib/Classes/ContextSensitive/Closure/Bijection.lean)

### Palomar challenge

The repository root contains a Palomar statement/proof split:

- [`Challenge.lean`](Challenge.lean) imports only Mathlib and gives transparent
  definitions plus the theorem statements for the grammar hierarchy, automata
  characterizations, strict inclusions, Linear/DPDA incomparability, and the
  closure table above.
- [`Solution.lean`](Solution.lean) imports `Langlib`, whose existing declarations
  supply the proofs registered in [`comparator.json`](comparator.json).

The challenge intentionally excludes the decidability results for this submission.
Its scope also reflects the current limits of the library: indexed languages are
defined by indexed grammars, but nested-stack automata and their characterization
are not yet formalized; linear languages currently have only their grammar
characterization; deterministic LBAs are included in nondeterministic LBAs, but the
reverse inclusion is not claimed; and the recursive-language class is presented by
always-halting Mathlib `TM0` machines rather than by a second, proved-equivalent
tape-machine model.

### Decidability

Membership is the uniform word problem for a concrete presentation: the input is a
valid encoded automaton or grammar together with a word.  `ComputableMembership`
[🔗](src/Langlib/Utilities/ComputabilityPredicates.lean) takes an optional validity
promise, requires valid codes to present exactly the stated language class, and
requires one partial-recursive evaluator to halt and answer correctly on every
valid code-and-word pair.  It separately requires raw encoded membership to be
uniformly recursively enumerable; this prevents the semantic decoding map itself
from hiding a non-r.e. membership oracle.

The remaining columns use the corresponding uniform emptiness, universality, and
equivalence problems for the indicated standard presentation.

| Language | Membership | Emptiness | Universality | Equivalence |
| --- | --- | --- | --- | --- |
| Regular | ✓ [🔗](src/Langlib/Classes/Regular/Decidability/Membership.lean) | ✓ [🔗](src/Langlib/Classes/Regular/Decidability/Emptiness.lean) | ✓ [🔗](src/Langlib/Classes/Regular/Decidability/Universality.lean) | ✓ [🔗](src/Langlib/Classes/Regular/Decidability/Equivalence.lean) |
| Deterministic context-free | ✓ [🔗](src/Langlib/Classes/DeterministicContextFree/Decidability/Membership.lean) | ✓ [🔗](src/Langlib/Classes/DeterministicContextFree/Decidability/Emptiness.lean) | ✓ | ✓ |
| Context-free | ✓ [🔗](src/Langlib/Classes/ContextFree/Decidability/Membership.lean) | ✓ [🔗](src/Langlib/Classes/ContextFree/Decidability/Emptiness.lean) | ✗ | ✗ |
| Context-sensitive | ✓ [🔗](src/Langlib/Classes/ContextSensitive/Decidability/Characterization.lean) | ✗ | ✗ | ✗ |
| Recursive | ✓ [🔗](src/Langlib/Classes/Recursive/Decidability/Membership.lean) | ✗ [🔗](src/Langlib/Classes/Recursive/Decidability/Emptiness.lean) | ✗ [🔗](src/Langlib/Classes/Recursive/Decidability/Universality.lean) | ✗ [🔗](src/Langlib/Classes/Recursive/Decidability/Equivalence.lean) |
| Recursively enumerable | ✗ [🔗](src/Langlib/Classes/RecursivelyEnumerable/Decidability/Membership.lean) | ✗ [🔗](src/Langlib/Classes/RecursivelyEnumerable/Decidability/Emptiness.lean) | ✗ [🔗](src/Langlib/Classes/RecursivelyEnumerable/Decidability/Universality.lean) | ✗ [🔗](src/Langlib/Classes/RecursivelyEnumerable/Decidability/Equivalence.lean) |

For Recursive membership, the input program is promised to be an always-halting
decider.  The linked theorem supplies one universal evaluator taking the raw program
code and word jointly, proves that it halts and is correct under that promise, and
shows that valid codes present exactly the recursive languages over every finite
computably encoded alphabet.  Emptiness, universality, and equivalence are
undecidable for this presentation over every nonempty computably encoded alphabet;
nonemptiness is optimal because an empty alphabet has only the empty word.  The
separate diagonal result
[🔗](src/Langlib/Classes/Recursive/Decidability/UniformMembership.lean) says that
these semantically valid programs cannot instead be replaced by an adequate
`Primcodable` type on which membership is total for every raw code; that is a
different, stronger requirement.

## How To Use The Library

For most uses, import the hub:

```lean
import Langlib
```

If you only need one part of the development, import the corresponding module directly, for example:

```lean
import Langlib.Classes.ContextFree.Definition
import Langlib.Grammars.ContextFree.Definition
import Langlib.Automata.Pushdown.Equivalence.ContextFree
import Langlib.Classes.Regular.Decidability.Membership
import Langlib.Classes.Recursive.Decidability.Membership
```

The files in [test/LanglibTest](test/LanglibTest) provide small worked examples:

- [test/LanglibTest/DemoContextFree.lean](test/LanglibTest/DemoContextFree.lean)
- [test/LanglibTest/DemoContextSensitive.lean](test/LanglibTest/DemoContextSensitive.lean)
- [test/LanglibTest/DemoUnrestricted.lean](test/LanglibTest/DemoUnrestricted.lean)

To build the library and examples, run:

```sh
lake build
```

## Installation Instructions

To install Lean 4, follow the [Lean community manual](https://leanprover-community.github.io/get_started.html).

To download and build this project, run:

```sh
git clone https://github.com/nielstron/langlib
cd langlib
lake build
```

## Acknowledgements

This repository started as a Lean 4 port of
[madvorak/grammars](https://github.com/madvorak/grammars).
It further includes a port of the Pumping Lemma proof from [AlexLoitzl/pumping_cfg](https://github.com/AlexLoitzl/pumping_cfg/) and the equivalence proof between CFGs and PDAs from [shetzl/autth](https://github.com/shetzl/autth/tree/PDA).

> A part of this repository was created with the help of [Aristotle](https://aristotle.harmonic.fun). It's an amazing tool for ambitious proofs. Special thanks to the developers to provide this tool to the community!

## License

The repository default is the [BSD 2-Clause License](LICENSE.md). Source files
with an explicit Apache-2.0 header remain under those file-level terms; see the
[licensing notice](NOTICE.md) and the included [Apache 2.0 text](licenses/Apache-2.0.txt).
