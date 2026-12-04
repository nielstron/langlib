module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Definition
public import Langlib.Classes.ContextFree.NormalForms.ChomskyNormalForm
public import Langlib.Classes.ContextFree.Pumping.CountingSteps
public import Langlib.Grammars.ContextFree.MathlibCFG
public import Langlib.Grammars.ContextFree.UnrestrictedCharacterization
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Union
import Langlib.Classes.ContextFree.Basics.Elementary
import Langlib.Classes.ContextFree.Closure.Union
import Langlib.Classes.ContextFree.NormalForms.ChomskyNormalFormTranslation
import Langlib.Classes.ContextFree.Pumping.ParseTree

@[expose]
public section

/-!
# Greibach Normal Form

This file defines Greibach Normal Form (GNF) grammars, proves the exact derivation-length bound
for GNF grammars (`w.length` steps for any terminal word `w`), and converts any Chomsky Normal
Form grammar directly into an equivalent **2-Greibach Normal Form** grammar (where every rule has
the form `A → a`, `A → a B`, or `A → a B C`) via a left-corner / left-spine construction.

## Main declarations

- `GreibachNormalFormRule`, `GreibachNormalFormGrammar`
- `GreibachNormalFormGrammar.toCFG`, `GreibachNormalFormGrammar.toCFG_language`
- `grammar_greibach`, `grammar_greibach_extended`
- `GreibachNormalFormGrammar.derivesIn_nonterminals_length`
- `GreibachNormalFormGrammar.derivesIn_length_of_mem_language`
- `ChomskyNormalFormGrammar.toGNF`, `ChomskyNormalFormGrammar.toGNF_language`
- `exists_greibachNormalForm_of_isContextFree`, `exists_greibachNormalForm_of_is_CF`
- `is_CF_iff_exists_greibachNormalForm`, `is_CF_iff_grammar_greibach_extended`
-/

open scoped Classical

/-- A production rule in Greibach Normal Form: `input → first rest₁ … restₖ`,
where `first : T` is a terminal and `rest : List N` is a list of nonterminals. -/
public inductive GreibachNormalFormRule (T : Type) (N : Type) where
  | prod (input : N) (first : T) (rest : List N) : GreibachNormalFormRule T N
deriving DecidableEq

/-- A context-free grammar in Greibach Normal Form. -/
public structure GreibachNormalFormGrammar (T : Type) where
  /-- Type of nonterminals. -/
  NT : Type
  /-- Initial nonterminal. -/
  initial : NT
  /-- Finite set of Greibach Normal Form rules. -/
  rules : Finset (GreibachNormalFormRule T NT)

namespace GreibachNormalFormRule

variable {T N : Type}

/-- Left-hand side nonterminal of a GNF rule. -/
@[simp]
public def input : GreibachNormalFormRule T N → N
  | prod A _ _ => A

/-- Leading terminal on the right-hand side of a GNF rule. -/
@[simp]
public def first : GreibachNormalFormRule T N → T
  | prod _ a _ => a

/-- Trailing nonterminals on the right-hand side of a GNF rule. -/
@[simp]
public def rest : GreibachNormalFormRule T N → List N
  | prod _ _ bs => bs

/-- Right-hand side symbol string of a GNF rule. -/
@[simp]
public def output (r : GreibachNormalFormRule T N) : List (Symbol T N) :=
  Symbol.terminal r.first :: r.rest.map Symbol.nonterminal

/-- Convert a GNF rule to a Mathlib `ContextFreeRule`. -/
@[simp]
public def toCFGRule (r : GreibachNormalFormRule T N) : ContextFreeRule T N :=
  ⟨r.input, r.output⟩

/-- Single-step rewriting by a GNF rule `r`. -/
public inductive Rewrites (r : GreibachNormalFormRule T N) :
    List (Symbol T N) → List (Symbol T N) → Prop where
  | head (s : List (Symbol T N)) :
      Rewrites r (Symbol.nonterminal r.input :: s) (r.output ++ s)
  | cons (x : Symbol T N) {u₁ u₂ : List (Symbol T N)} (h : Rewrites r u₁ u₂) :
      Rewrites r (x :: u₁) (x :: u₂)

public lemma Rewrites.toCFGRule_match {r : GreibachNormalFormRule T N}
    {u v : List (Symbol T N)} (h : r.Rewrites u v) :
    r.toCFGRule.Rewrites u v := by
  induction h with
  | head s => exact ContextFreeRule.Rewrites.head s
  | cons x _ ih => exact ContextFreeRule.Rewrites.cons x ih

public lemma Rewrites.match_toCFGRule {r : GreibachNormalFormRule T N}
    {u v : List (Symbol T N)} (h : r.toCFGRule.Rewrites u v) :
    r.Rewrites u v := by
  induction h with
  | head s => exact Rewrites.head s
  | cons x _ ih => exact Rewrites.cons x ih

public theorem rewrites_iff_toCFGRule {r : GreibachNormalFormRule T N}
    {u v : List (Symbol T N)} :
    r.Rewrites u v ↔ r.toCFGRule.Rewrites u v :=
  ⟨Rewrites.toCFGRule_match, Rewrites.match_toCFGRule⟩

end GreibachNormalFormRule

namespace GreibachNormalFormGrammar

variable {T : Type}

/-- One-step production relation of a GNF grammar. -/
public def Produces (G : GreibachNormalFormGrammar T)
    (u v : List (Symbol T G.NT)) : Prop :=
  ∃ r ∈ G.rules, r.Rewrites u v

/-- Multi-step derivation relation of a GNF grammar. -/
public abbrev Derives (G : GreibachNormalFormGrammar T) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Relation.ReflTransGen G.Produces

/-- String generation from the initial nonterminal of a GNF grammar. -/
public def Generates (G : GreibachNormalFormGrammar T)
    (u : List (Symbol T G.NT)) : Prop :=
  G.Derives [Symbol.nonterminal G.initial] u

/-- Language generated by a GNF grammar. -/
public def language (G : GreibachNormalFormGrammar T) : Language T :=
  { w | G.Generates (w.map Symbol.terminal) }

@[simp]
public lemma mem_language_iff (G : GreibachNormalFormGrammar T) (w : List T) :
    w ∈ G.language ↔ G.Generates (w.map Symbol.terminal) :=
  Iff.rfl

/-- Underlying Mathlib `ContextFreeGrammar` of a `GreibachNormalFormGrammar`. -/
@[reducible]
public noncomputable def toCFG (G : GreibachNormalFormGrammar T) : ContextFreeGrammar T where
  NT := G.NT
  initial := G.initial
  rules := G.rules.image GreibachNormalFormRule.toCFGRule

public lemma Produces.toCFG_iff {G : GreibachNormalFormGrammar T}
    {u v : List (Symbol T G.NT)} :
    G.Produces u v ↔ G.toCFG.Produces u v := by
  constructor
  · rintro ⟨r, hr, hrew⟩
    exact ⟨r.toCFGRule, Finset.mem_image_of_mem _ hr, hrew.toCFGRule_match⟩
  · rintro ⟨r', hr', hrew⟩
    change r' ∈ G.rules.image GreibachNormalFormRule.toCFGRule at hr'
    rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
    exact ⟨r, hr, GreibachNormalFormRule.Rewrites.match_toCFGRule hrew⟩

public lemma Derives.toCFG_iff {G : GreibachNormalFormGrammar T}
    {u v : List (Symbol T G.NT)} :
    G.Derives u v ↔ G.toCFG.Derives u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hp ih => exact ih.trans_produces (Produces.toCFG_iff.mp hp)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hp ih => exact Relation.ReflTransGen.tail ih (Produces.toCFG_iff.mpr hp)

public lemma Generates.toCFG_iff {G : GreibachNormalFormGrammar T}
    {u : List (Symbol T G.NT)} :
    G.Generates u ↔ G.toCFG.Generates u :=
  Derives.toCFG_iff

@[simp]
public theorem toCFG_language (G : GreibachNormalFormGrammar T) :
    G.toCFG.language = G.language := by
  ext w
  exact Generates.toCFG_iff.symm

public theorem language_isContextFree (G : GreibachNormalFormGrammar T) :
    G.language.IsContextFree :=
  ⟨G.toCFG, G.toCFG_language⟩

public theorem language_is_CF (G : GreibachNormalFormGrammar T) :
    is_CF G.language :=
  is_CF_iff_isContextFree.mpr G.language_isContextFree

/-! ## Exact Derivation-Length Bound -/

/-- Number of terminal symbols occurring in a sentential form. -/
public def countTerminals {N : Type} : List (Symbol T N) → ℕ
  | [] => 0
  | Symbol.terminal _ :: xs => countTerminals xs + 1
  | Symbol.nonterminal _ :: xs => countTerminals xs

@[simp]
private lemma countTerminals_nil {N : Type} :
    countTerminals ([] : List (Symbol T N)) = 0 := rfl

@[simp]
private lemma countTerminals_cons_terminal {N : Type} (a : T) (xs : List (Symbol T N)) :
    countTerminals (Symbol.terminal a :: xs) = countTerminals xs + 1 := rfl

@[simp]
private lemma countTerminals_cons_nonterminal {N : Type} (A : N) (xs : List (Symbol T N)) :
    countTerminals (Symbol.nonterminal A :: xs) = countTerminals xs := rfl

private lemma countTerminals_append {N : Type} (u v : List (Symbol T N)) :
    countTerminals (u ++ v) = countTerminals u + countTerminals v := by
  induction u with
  | nil => simp
  | cons s u ih =>
    cases s <;> simp [ih, Nat.add_right_comm]

@[simp]
private lemma countTerminals_map_nonterminal {N : Type} (u : List N) :
    countTerminals (u.map (Symbol.nonterminal (T := T))) = 0 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simpa using ih

@[simp]
private lemma countTerminals_map_terminal {N : Type} (w : List T) :
    countTerminals (w.map (Symbol.terminal (N := N))) = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma countTerminals_produces {G : GreibachNormalFormGrammar T}
    {u v : List (Symbol T G.NT)} (h : G.toCFG.Produces u v) :
    countTerminals v = countTerminals u + 1 := by
  rcases h with ⟨r', hr', hrew⟩
  change r' ∈ G.rules.image GreibachNormalFormRule.toCFGRule at hr'
  rcases Finset.mem_image.mp hr' with ⟨r, _, rfl⟩
  rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
  simp [countTerminals_append, Nat.add_assoc]

private lemma cfg_countTerminals_derivesIn {g : ContextFreeGrammar T}
    (hstep_eq : ∀ {u v : List (Symbol T g.NT)}, g.Produces u v →
      countTerminals v = countTerminals u + 1)
    {u v : List (Symbol T g.NT)} {n : ℕ} (h : g.DerivesIn u v n) :
    countTerminals v = countTerminals u + n := by
  induction h with
  | refl => simp
  | tail _ _ _ _ hstep ih =>
    rw [hstep_eq hstep, ih, Nat.add_assoc]

public theorem countTerminals_derivesIn {G : GreibachNormalFormGrammar T}
    {u v : List (Symbol T G.NT)} {n : ℕ} (h : G.toCFG.DerivesIn u v n) :
    countTerminals v = countTerminals u + n :=
  cfg_countTerminals_derivesIn countTerminals_produces h

/-- Every derivation of a terminal word `w` from a string of nonterminals `u` in a GNF grammar
takes *exactly* `w.length` steps. -/
public theorem derivesIn_nonterminals_length (G : GreibachNormalFormGrammar T)
    {u : List G.NT} {w : List T} {n : ℕ}
    (h : G.toCFG.DerivesIn (u.map Symbol.nonterminal) (w.map Symbol.terminal) n) :
    n = w.length := by
  have hc := countTerminals_derivesIn h
  rw [countTerminals_map_terminal, countTerminals_map_nonterminal, Nat.zero_add] at hc
  exact hc.symm

public theorem derivesIn_of_derives_nonterminals (G : GreibachNormalFormGrammar T)
    {u : List G.NT} {w : List T}
    (h : G.toCFG.Derives (u.map Symbol.nonterminal) (w.map Symbol.terminal)) :
    G.toCFG.DerivesIn (u.map Symbol.nonterminal) (w.map Symbol.terminal) w.length := by
  obtain ⟨n, hn⟩ := (ContextFreeGrammar.derives_iff_derivesIn G.toCFG _ _).mp h
  exact G.derivesIn_nonterminals_length hn ▸ hn

public theorem derives_nonterminals_iff_derivesIn_length (G : GreibachNormalFormGrammar T)
    (u : List G.NT) (w : List T) :
    G.toCFG.Derives (u.map Symbol.nonterminal) (w.map Symbol.terminal) ↔
      G.toCFG.DerivesIn (u.map Symbol.nonterminal) (w.map Symbol.terminal) w.length :=
  ⟨G.derivesIn_of_derives_nonterminals,
    fun h => (ContextFreeGrammar.derives_iff_derivesIn G.toCFG _ _).mpr ⟨w.length, h⟩⟩

/-- Every word in the language of a GNF grammar is non-empty. -/
public theorem ne_nil_of_mem_language {G : GreibachNormalFormGrammar T}
    {w : List T} (hw : w ∈ G.language) : w ≠ [] := by
  rintro rfl
  have hcfg : G.toCFG.Derives ([G.initial].map Symbol.nonterminal)
      (([] : List T).map Symbol.terminal) :=
    Generates.toCFG_iff.mp hw
  have h0 : G.toCFG.DerivesIn ([G.initial].map Symbol.nonterminal)
      (([] : List T).map Symbol.terminal) 0 :=
    G.derivesIn_of_derives_nonterminals hcfg
  cases h0

@[simp]
public theorem nil_notMem_language (G : GreibachNormalFormGrammar T) :
    [] ∉ G.language :=
  fun h => G.ne_nil_of_mem_language h rfl

/-- Any word `w ∈ G.language` is derived from `[G.initial]` in *exactly* `w.length` steps. -/
public theorem derivesIn_length_of_mem_language {G : GreibachNormalFormGrammar T}
    {w : List T} (hw : w ∈ G.language) :
    G.toCFG.DerivesIn [Symbol.nonterminal G.initial] (w.map Symbol.terminal) w.length := by
  have hcfg : G.toCFG.Derives ([G.initial].map Symbol.nonterminal) (w.map Symbol.terminal) :=
    Generates.toCFG_iff.mp hw
  exact G.derivesIn_of_derives_nonterminals hcfg

public theorem mem_language_iff_derivesIn_length (G : GreibachNormalFormGrammar T) (w : List T) :
    w ∈ G.language ↔
      G.toCFG.DerivesIn [Symbol.nonterminal G.initial] (w.map Symbol.terminal) w.length := by
  rw [← G.toCFG_language, ContextFreeGrammar.mem_language_iff]
  exact G.derives_nonterminals_iff_derivesIn_length [G.initial] w

end GreibachNormalFormGrammar

/-! ## Unrestricted Grammar Predicates for Greibach Normal Form -/

section UnrestrictedPredicates

variable {T : Type}

/-- An output string is in Greibach form if it starts with a terminal followed by zero or more
nonterminals. -/
public def greibach_output {N : Type} (s : List (symbol T N)) : Prop :=
  ∃ (a : T) (rest : List N), s = symbol.terminal a :: rest.map symbol.nonterminal

/-- An unrestricted grammar `g : grammar T` is in strict Greibach Normal Form if every rule is
context-free and has output of the form `a B₁ … Bₖ`. -/
public def grammar_greibach (g : grammar T) : Prop :=
  ∀ r ∈ g.rules, r.input_L = [] ∧ r.input_R = [] ∧ greibach_output r.output_string

/-- An unrestricted grammar `g : grammar T` is in extended Greibach Normal Form if every rule is
context-free and either has Greibach output `a B₁ … Bₖ`, or is an isolated empty rule
`initial → []` where `initial` never appears on any right-hand side. -/
public def grammar_greibach_extended (g : grammar T) : Prop :=
  ∀ r ∈ g.rules, r.input_L = [] ∧ r.input_R = [] ∧
    (greibach_output r.output_string ∨
      (r.input_N = g.initial ∧ r.output_string = [] ∧
        ∀ r' ∈ g.rules, symbol.nonterminal g.initial ∉ r'.output_string))

public theorem grammar_context_free_of_greibach {g : grammar T}
    (hg : grammar_greibach g) : grammar_context_free g :=
  fun r hr => ⟨(hg r hr).1, (hg r hr).2.1⟩

public theorem grammar_greibach_extended_of_greibach {g : grammar T}
    (hg : grammar_greibach g) : grammar_greibach_extended g :=
  fun r hr => ⟨(hg r hr).1, (hg r hr).2.1, Or.inl (hg r hr).2.2⟩

public theorem grammar_context_free_of_greibach_extended {g : grammar T}
    (hg : grammar_greibach_extended g) : grammar_context_free g :=
  fun r hr => ⟨(hg r hr).1, (hg r hr).2.1⟩

/-- Convert a `GreibachNormalFormGrammar` to Langlib's `grammar T`. -/
public noncomputable def GreibachNormalFormGrammar.toGrammar
    (G : GreibachNormalFormGrammar T) : grammar T :=
  grammar_of_cfg (cfg_of_mathlib_cfg G.toCFG)

public theorem GreibachNormalFormGrammar.toGrammar_greibach
    (G : GreibachNormalFormGrammar T) :
    grammar_greibach G.toGrammar := by
  intro r hr
  change r ∈ (cfg_of_mathlib_cfg G.toCFG).rules.map _ at hr
  obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr
  change r₁ ∈ G.toCFG.rules.toList.map _ at hr₁
  obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₁
  rw [Finset.mem_toList] at hr₂
  change r₂ ∈ G.rules.image GreibachNormalFormRule.toCFGRule at hr₂
  obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hr₂
  refine ⟨rfl, rfl, r₀.first, r₀.rest, ?_⟩
  simp [lssymbol_of_lsSymbol, symbol_of_Symbol, List.map_map]
  rfl

public theorem GreibachNormalFormGrammar.toGrammar_language
    (G : GreibachNormalFormGrammar T) :
    grammar_language G.toGrammar = G.language := by
  rw [GreibachNormalFormGrammar.toGrammar, ← CF_language_eq_grammar_language,
    ← mathlib_language_eq_CF_language, G.toCFG_language]

end UnrestrictedPredicates

/-! ## Direct Conversion from Chomsky Normal Form to 2-Greibach Normal Form -/

namespace ChomskyNormalFormGrammar

section ToGNF

variable {T : Type}

/-- Finite set of nonterminals occurring in a CNF grammar (including `initial`). -/
public noncomputable def gnfUsedNT (g : ChomskyNormalFormGrammar T) : Finset g.NT :=
  {g.initial} ∪ g.rules.biUnion fun r =>
    match r with
    | .leaf n _ => {n}
    | .node n l r => {n, l, r}

private lemma initial_mem_gnfUsedNT (g : ChomskyNormalFormGrammar T) :
    g.initial ∈ g.gnfUsedNT := by
  simp [gnfUsedNT]

private lemma node_mem_gnfUsedNT {g : ChomskyNormalFormGrammar T} {A B C : g.NT}
    (h : ChomskyNormalFormRule.node A B C ∈ g.rules) :
    A ∈ g.gnfUsedNT ∧ B ∈ g.gnfUsedNT ∧ C ∈ g.gnfUsedNT := by
  refine ⟨?_, ?_, ?_⟩ <;> {
    simp only [gnfUsedNT, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    exact Or.inr ⟨.node A B C, h, by simp⟩
  }

/-- Nonterminals of the 2-GNF grammar associated with a CNF grammar `g`:
- `Sum.inl A` generates the terminal words derived from `A`;
- `Sum.inr (B, A)` generates the terminal words `w` such that `A ⇒* B w` in `g`. -/
public abbrev GNFNT (g : ChomskyNormalFormGrammar T) : Type :=
  g.NT ⊕ (g.NT × g.NT)

/-- Rules of the 2-GNF conversion of a CNF grammar `g`. -/
public noncomputable def gnfRules (g : ChomskyNormalFormGrammar T) :
    Finset (GreibachNormalFormRule T g.GNFNT) :=
  let r1 : Finset (GreibachNormalFormRule T g.GNFNT) :=
    g.rules.biUnion fun
      | .leaf A a => {.prod (.inl A) a []}
      | .node _ _ _ => ∅
  let r2 : Finset (GreibachNormalFormRule T g.GNFNT) :=
    g.gnfUsedNT.biUnion fun A =>
      g.rules.biUnion fun
        | .leaf B a => {.prod (.inl A) a [.inr (B, A)]}
        | .node _ _ _ => ∅
  let r34 : Finset (GreibachNormalFormRule T g.GNFNT) :=
    g.rules.biUnion fun
      | .leaf _ _ => ∅
      | .node A B C =>
        g.rules.biUnion fun
          | .leaf D b =>
            (if D = C then {.prod (.inr (B, A)) b []} else ∅) ∪
              {.prod (.inr (B, A)) b [.inr (D, C)]}
          | .node _ _ _ => ∅
  let r56 : Finset (GreibachNormalFormRule T g.GNFNT) :=
    g.gnfUsedNT.biUnion fun A =>
      g.rules.biUnion fun
        | .leaf _ _ => ∅
        | .node X B C =>
          g.rules.biUnion fun
            | .leaf D b =>
              (if D = C then {.prod (.inr (B, A)) b [.inr (X, A)]} else ∅) ∪
                {.prod (.inr (B, A)) b [.inr (D, C), .inr (X, A)]}
            | .node _ _ _ => ∅
  r1 ∪ r2 ∪ r34 ∪ r56

/-- Convert a Chomsky Normal Form grammar directly into an equivalent **2-Greibach Normal Form**
grammar (every rule has at most 2 nonterminals on the right-hand side). -/
@[reducible]
public noncomputable def toGNF (g : ChomskyNormalFormGrammar T) :
    GreibachNormalFormGrammar T where
  NT := g.GNFNT
  initial := .inl g.initial
  rules := g.gnfRules

/-! ### Rule membership and shape lemmas for `toGNF` -/

private lemma mem_toGNF_r1 {g : ChomskyNormalFormGrammar T} {A : g.NT} {a : T}
    (h : ChomskyNormalFormRule.leaf A a ∈ g.rules) :
    GreibachNormalFormRule.prod (.inl A) a [] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  left; left; left
  exact Finset.mem_biUnion.mpr ⟨.leaf A a, h, by simp⟩

private lemma mem_toGNF_r2 {g : ChomskyNormalFormGrammar T} {A B : g.NT} {a : T}
    (hA : A ∈ g.gnfUsedNT) (hB : ChomskyNormalFormRule.leaf B a ∈ g.rules) :
    GreibachNormalFormRule.prod (.inl A) a [.inr (B, A)] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  left; left; right
  refine Finset.mem_biUnion.mpr ⟨A, hA, ?_⟩
  exact Finset.mem_biUnion.mpr ⟨.leaf B a, hB, by simp⟩

private lemma mem_toGNF_r3 {g : ChomskyNormalFormGrammar T} {A B C : g.NT} {b : T}
    (hnode : ChomskyNormalFormRule.node A B C ∈ g.rules)
    (hleaf : ChomskyNormalFormRule.leaf C b ∈ g.rules) :
    GreibachNormalFormRule.prod (.inr (B, A)) b [] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  left; right
  refine Finset.mem_biUnion.mpr ⟨.node A B C, hnode, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.leaf C b, hleaf, ?_⟩
  simp

private lemma mem_toGNF_r4 {g : ChomskyNormalFormGrammar T} {A B C D : g.NT} {b : T}
    (hnode : ChomskyNormalFormRule.node A B C ∈ g.rules)
    (hleaf : ChomskyNormalFormRule.leaf D b ∈ g.rules) :
    GreibachNormalFormRule.prod (.inr (B, A)) b [.inr (D, C)] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  left; right
  refine Finset.mem_biUnion.mpr ⟨.node A B C, hnode, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.leaf D b, hleaf, ?_⟩
  simp

private lemma mem_toGNF_r5 {g : ChomskyNormalFormGrammar T} {A X B C : g.NT} {b : T}
    (hA : A ∈ g.gnfUsedNT)
    (hnode : ChomskyNormalFormRule.node X B C ∈ g.rules)
    (hleaf : ChomskyNormalFormRule.leaf C b ∈ g.rules) :
    GreibachNormalFormRule.prod (.inr (B, A)) b [.inr (X, A)] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  right
  refine Finset.mem_biUnion.mpr ⟨A, hA, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.node X B C, hnode, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.leaf C b, hleaf, ?_⟩
  simp

private lemma mem_toGNF_r6 {g : ChomskyNormalFormGrammar T} {A X B C D : g.NT} {b : T}
    (hA : A ∈ g.gnfUsedNT)
    (hnode : ChomskyNormalFormRule.node X B C ∈ g.rules)
    (hleaf : ChomskyNormalFormRule.leaf D b ∈ g.rules) :
    GreibachNormalFormRule.prod (.inr (B, A)) b [.inr (D, C), .inr (X, A)] ∈ g.toGNF.rules := by
  simp only [toGNF, gnfRules, Finset.mem_union]
  right
  refine Finset.mem_biUnion.mpr ⟨A, hA, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.node X B C, hnode, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨.leaf D b, hleaf, ?_⟩
  simp

/-- Inductive characterization of the 6 rule schemas in `g.toGNF.rules`. -/
private inductive ToGNFRuleSpec (g : ChomskyNormalFormGrammar T) :
    GreibachNormalFormRule T g.GNFNT → Prop where
  | r1 (A : g.NT) (a : T) :
      ChomskyNormalFormRule.leaf A a ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inl A) a [])
  | r2 (A B : g.NT) (a : T) :
      A ∈ g.gnfUsedNT → ChomskyNormalFormRule.leaf B a ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inl A) a [.inr (B, A)])
  | r3 (A B C : g.NT) (b : T) :
      ChomskyNormalFormRule.node A B C ∈ g.rules →
      ChomskyNormalFormRule.leaf C b ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inr (B, A)) b [])
  | r4 (A B C D : g.NT) (b : T) :
      ChomskyNormalFormRule.node A B C ∈ g.rules →
      ChomskyNormalFormRule.leaf D b ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inr (B, A)) b [.inr (D, C)])
  | r5 (A X B C : g.NT) (b : T) :
      A ∈ g.gnfUsedNT →
      ChomskyNormalFormRule.node X B C ∈ g.rules →
      ChomskyNormalFormRule.leaf C b ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inr (B, A)) b [.inr (X, A)])
  | r6 (A X B C D : g.NT) (b : T) :
      A ∈ g.gnfUsedNT →
      ChomskyNormalFormRule.node X B C ∈ g.rules →
      ChomskyNormalFormRule.leaf D b ∈ g.rules →
      ToGNFRuleSpec g (.prod (.inr (B, A)) b [.inr (D, C), .inr (X, A)])

private lemma toGNFRuleSpec_of_mem {g : ChomskyNormalFormGrammar T}
    {r : GreibachNormalFormRule T g.GNFNT} (hr : r ∈ g.toGNF.rules) :
    ToGNFRuleSpec g r := by
  simp only [toGNF, gnfRules, Finset.mem_union] at hr
  rcases hr with ((hr1 | hr2) | hr34) | hr56
  · rw [Finset.mem_biUnion] at hr1
    rcases hr1 with ⟨r₀, hr₀, hmem⟩
    cases r₀ with
    | leaf A a =>
      simp only [Finset.mem_singleton] at hmem
      exact hmem ▸ ToGNFRuleSpec.r1 A a hr₀
    | node _ _ _ => simp at hmem
  · rw [Finset.mem_biUnion] at hr2
    rcases hr2 with ⟨A, hA, hr2⟩
    rw [Finset.mem_biUnion] at hr2
    rcases hr2 with ⟨r₀, hr₀, hmem⟩
    cases r₀ with
    | leaf B a =>
      simp only [Finset.mem_singleton] at hmem
      exact hmem ▸ ToGNFRuleSpec.r2 A B a hA hr₀
    | node _ _ _ => simp at hmem
  · rw [Finset.mem_biUnion] at hr34
    rcases hr34 with ⟨r₀, hr₀, hr34⟩
    cases r₀ with
    | leaf _ _ => simp at hr34
    | node A B C =>
      rw [Finset.mem_biUnion] at hr34
      rcases hr34 with ⟨r₁, hr₁, hmem⟩
      cases r₁ with
      | node _ _ _ => simp at hmem
      | leaf D b =>
        simp only [Finset.mem_union, Finset.mem_singleton] at hmem
        rcases hmem with h3 | rfl
        · split_ifs at h3 with hDC
          · subst hDC
            simp only [Finset.mem_singleton] at h3
            exact h3 ▸ ToGNFRuleSpec.r3 A B D b hr₀ hr₁
          · simp at h3
        · exact ToGNFRuleSpec.r4 A B C D b hr₀ hr₁
  · rw [Finset.mem_biUnion] at hr56
    rcases hr56 with ⟨A, hA, hr56⟩
    rw [Finset.mem_biUnion] at hr56
    rcases hr56 with ⟨r₀, hr₀, hr56⟩
    cases r₀ with
    | leaf _ _ => simp at hr56
    | node X B C =>
      rw [Finset.mem_biUnion] at hr56
      rcases hr56 with ⟨r₁, hr₁, hmem⟩
      cases r₁ with
      | node _ _ _ => simp at hmem
      | leaf D b =>
        simp only [Finset.mem_union, Finset.mem_singleton] at hmem
        rcases hmem with h5 | rfl
        · split_ifs at h5 with hDC
          · subst hDC
            simp only [Finset.mem_singleton] at h5
            exact h5 ▸ ToGNFRuleSpec.r5 A X B D b hA hr₀ hr₁
          · simp at h5
        · exact ToGNFRuleSpec.r6 A X B C D b hA hr₀ hr₁

/-- Every rule of `g.toGNF` has at most 2 trailing nonterminals (2-Greibach Normal Form). -/
public theorem toGNF_rest_length_le_two (g : ChomskyNormalFormGrammar T) :
    ∀ r ∈ g.toGNF.rules, r.rest.length ≤ 2 := by
  intro r hr
  cases toGNFRuleSpec_of_mem hr <;> simp

/-! ### Helper derivation lemmas for GNF & CNF -/

private lemma gnf_derives_0 {G : GreibachNormalFormGrammar T} {Z : G.NT} {a : T}
    (hr : GreibachNormalFormRule.prod Z a [] ∈ G.rules) :
    G.toCFG.Derives [Symbol.nonterminal Z] ([a].map Symbol.terminal) := by
  have hp : G.toCFG.Produces [Symbol.nonterminal Z] [Symbol.terminal a] := by
    have h0 := GreibachNormalFormGrammar.Produces.toCFG_iff.mp
      ⟨.prod Z a [], hr, .head []⟩
    simpa using h0
  exact hp.single

private lemma gnf_derives_1 {G : GreibachNormalFormGrammar T} {Z Y₁ : G.NT} {a : T} {u₁ : List T}
    (hr : GreibachNormalFormRule.prod Z a [Y₁] ∈ G.rules)
    (h₁ : G.toCFG.Derives [Symbol.nonterminal Y₁] (u₁.map Symbol.terminal)) :
    G.toCFG.Derives [Symbol.nonterminal Z] ((a :: u₁).map Symbol.terminal) := by
  have hp : G.toCFG.Produces [Symbol.nonterminal Z]
      [Symbol.terminal a, Symbol.nonterminal Y₁] := by
    have h0 := GreibachNormalFormGrammar.Produces.toCFG_iff.mp
      ⟨.prod Z a [Y₁], hr, .head []⟩
    simpa using h0
  exact ContextFreeGrammar.Produces.trans_derives hp (h₁.append_left [Symbol.terminal a])

private lemma gnf_derives_2 {G : GreibachNormalFormGrammar T} {Z Y₁ Y₂ : G.NT} {a : T}
    {u₁ u₂ : List T}
    (hr : GreibachNormalFormRule.prod Z a [Y₁, Y₂] ∈ G.rules)
    (h₁ : G.toCFG.Derives [Symbol.nonterminal Y₁] (u₁.map Symbol.terminal))
    (h₂ : G.toCFG.Derives [Symbol.nonterminal Y₂] (u₂.map Symbol.terminal)) :
    G.toCFG.Derives [Symbol.nonterminal Z] ((a :: (u₁ ++ u₂)).map Symbol.terminal) := by
  have hp : G.toCFG.Produces [Symbol.nonterminal Z]
      [Symbol.terminal a, Symbol.nonterminal Y₁, Symbol.nonterminal Y₂] := by
    have h0 := GreibachNormalFormGrammar.Produces.toCFG_iff.mp
      ⟨.prod Z a [Y₁, Y₂], hr, .head []⟩
    simpa using h0
  have h12 : G.toCFG.Derives ([Symbol.nonterminal Y₁] ++ [Symbol.nonterminal Y₂])
      (u₁.map Symbol.terminal ++ u₂.map Symbol.terminal) :=
    (h₁.append_right [Symbol.nonterminal Y₂]).trans (h₂.append_left (u₁.map Symbol.terminal))
  have hall := h12.append_left [Symbol.terminal a]
  simpa [List.map_append] using ContextFreeGrammar.Produces.trans_derives hp hall

/-! ### Soundness (`g.toGNF.language ≤ g.language`) -/

private def gnfSem (g : ChomskyNormalFormGrammar T) : g.GNFNT → List T → Prop
  | .inl A, w => g.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)
  | .inr (B, A), w =>
      g.Derives [Symbol.nonterminal A] (Symbol.nonterminal B :: w.map Symbol.terminal)

private lemma cnf_produces_leaf {g : ChomskyNormalFormGrammar T} {A : g.NT} {a : T}
    (h : ChomskyNormalFormRule.leaf A a ∈ g.rules) (s : List (Symbol T g.NT)) :
    g.Produces (Symbol.nonterminal A :: s) (Symbol.terminal a :: s) :=
  ⟨.leaf A a, h, .head_leaf A a s⟩

private lemma cnf_produces_node {g : ChomskyNormalFormGrammar T} {A B C : g.NT}
    (h : ChomskyNormalFormRule.node A B C ∈ g.rules) (s : List (Symbol T g.NT)) :
    g.Produces (Symbol.nonterminal A :: s)
      (Symbol.nonterminal B :: Symbol.nonterminal C :: s) :=
  ⟨.node A B C, h, .head_node A B C s⟩

public lemma cfg_derivesIn_zero_eq {G : ContextFreeGrammar T} {u v : List (Symbol T G.NT)}
    (h : G.DerivesIn u v 0) : u = v := by
  cases h
  rfl

public lemma cfg_derivesIn_terminal_cons {G : ContextFreeGrammar T}
    {a : T} {s : List (Symbol T G.NT)} {w : List T} {n : ℕ}
    (h : G.DerivesIn (Symbol.terminal a :: s) (w.map Symbol.terminal) n) :
    ∃ u : List T, w = a :: u ∧ G.DerivesIn s (u.map Symbol.terminal) n := by
  have h' : G.DerivesIn ([Symbol.terminal a] ++ s) (w.map Symbol.terminal) n := h
  obtain ⟨x, y, m₁, m₂, hw, hx, hy, hn⟩ := h'.append_split
  have hx0 : m₁ = 0 ∧ x = [Symbol.terminal a] := by
    cases m₁ with
    | zero => exact ⟨rfl, (cfg_derivesIn_zero_eq hx).symm⟩
    | succ k =>
      obtain ⟨v, hp, _⟩ := hx.head_of_succ
      rcases hp with ⟨r, _, hrew⟩
      rcases hrew.exists_parts with ⟨p, q, hpq, _⟩
      cases p with
      | nil => simp at hpq
      | cons _ p' => cases p' <;> simp at hpq
  rcases hx0 with ⟨rfl, rfl⟩
  cases w with
  | nil => simp at hw
  | cons b u =>
    simp only [List.map_cons, List.singleton_append, List.cons.injEq,
      Symbol.terminal.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    rw [Nat.zero_add] at hn
    subst hn
    exact ⟨u, rfl, hy⟩

public lemma cfg_produces_singleton_nt {G : GreibachNormalFormGrammar T}
    {Z : G.NT} {v : List (Symbol T G.NT)} (h : G.toCFG.Produces [Symbol.nonterminal Z] v) :
    ∃ r ∈ G.rules, r.input = Z ∧ v = r.output := by
  rcases h with ⟨r', hr', hrew⟩
  change r' ∈ G.rules.image GreibachNormalFormRule.toCFGRule at hr'
  rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
  rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
  cases p with
  | nil =>
    simp only [List.nil_append, List.singleton_append, List.cons.injEq,
      Symbol.nonterminal.injEq] at hpq
    rcases hpq with ⟨hZ, rfl⟩
    exact ⟨r, hr, hZ.symm, by simp⟩
  | cons _ p' =>
    cases p' <;> simp at hpq

public lemma cfg_derivesIn_nil {G : ContextFreeGrammar T} {w : List T} {n : ℕ}
    (h : G.DerivesIn [] (w.map Symbol.terminal) n) : w = [] := by
  cases n with
  | zero =>
    have heq := cfg_derivesIn_zero_eq h
    cases w <;> simp at heq
    rfl
  | succ k =>
    obtain ⟨v, hp, _⟩ := h.head_of_succ
    rcases hp with ⟨r, _, hrew⟩
    rcases hrew.exists_parts with ⟨p, q, hpq, _⟩
    cases p <;> simp at hpq

private lemma toGNF_sound_aux (g : ChomskyNormalFormGrammar T) :
    ∀ (n : ℕ) (Z : g.GNFNT) (w : List T),
      g.toGNF.toCFG.DerivesIn [Symbol.nonterminal Z] (w.map Symbol.terminal) n →
      gnfSem g Z w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z w hder
    cases n with
    | zero =>
      have heq := cfg_derivesIn_zero_eq hder
      cases w <;> simp at heq
    | succ m =>
      obtain ⟨v, hp, hrest⟩ := hder.head_of_succ
      obtain ⟨r, hr, rfl, rfl⟩ := cfg_produces_singleton_nt hp
      simp only [GreibachNormalFormRule.output] at hrest
      obtain ⟨u, rfl, hrest'⟩ := cfg_derivesIn_terminal_cons hrest
      rcases toGNFRuleSpec_of_mem hr with
        ⟨A, a, h1⟩ | ⟨A, B, a, _, h2⟩ | ⟨A, B, C, b, hn3, hl3⟩ |
        ⟨A, B, C, D, b, hn4, hl4⟩ | ⟨A, X, B, C, b, _, hn5, hl5⟩ |
        ⟨A, X, B, C, D, b, _, hn6, hl6⟩
      · simp only [GreibachNormalFormRule.rest, List.map_nil] at hrest'
        have hu := cfg_derivesIn_nil hrest'
        subst hu
        exact (cnf_produces_leaf h1 []).single
      · simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hsem : gnfSem g (.inr (B, A)) u := ih m (Nat.lt_succ_self m) _ u hrest'
        exact hsem.trans_produces (cnf_produces_leaf h2 _)
      · simp only [GreibachNormalFormRule.rest, List.map_nil] at hrest'
        have hu := cfg_derivesIn_nil hrest'
        subst hu
        apply (cnf_produces_node hn3 []).trans_derives
        exact ((cnf_produces_leaf hl3 []).append_left [Symbol.nonterminal B]).single
      · simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hsem : g.Derives [Symbol.nonterminal C]
            (Symbol.nonterminal D :: u.map Symbol.terminal) :=
          ih m (Nat.lt_succ_self m) (.inr (D, C)) u hrest'
        have hC : g.Derives [Symbol.nonterminal C] ((b :: u).map Symbol.terminal) :=
          hsem.trans_produces (cnf_produces_leaf hl4 _)
        apply (cnf_produces_node hn4 []).trans_derives
        simpa using hC.append_left [Symbol.nonterminal B]
      · simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hsem : g.Derives [Symbol.nonterminal A]
            (Symbol.nonterminal X :: u.map Symbol.terminal) :=
          ih m (Nat.lt_succ_self m) (.inr (X, A)) u hrest'
        have hstep1 := hsem.trans_produces (cnf_produces_node hn5 (u.map Symbol.terminal))
        refine hstep1.trans_produces ?_
        exact ⟨_, hl5, .cons _ _ (.head_leaf _ _ _)⟩
      · simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hrest_app : g.toGNF.toCFG.DerivesIn
            ([Symbol.nonterminal (.inr (D, C))] ++ [Symbol.nonterminal (.inr (X, A))])
            (u.map Symbol.terminal) m := hrest'
        obtain ⟨x, y, m₁, m₂, hxy, hx, hy, hm⟩ := hrest_app.append_split
        obtain ⟨u₁, u₂, rfl, hx_eq, hy_eq⟩ := List.map_eq_append_iff.mp hxy
        rw [← hx_eq] at hx
        rw [← hy_eq] at hy
        have hDC : g.Derives [Symbol.nonterminal C]
            (Symbol.nonterminal D :: u₁.map Symbol.terminal) :=
          ih m₁ (by omega) (.inr (D, C)) u₁ hx
        have hXA : g.Derives [Symbol.nonterminal A]
            (Symbol.nonterminal X :: u₂.map Symbol.terminal) :=
          ih m₂ (by omega) (.inr (X, A)) u₂ hy
        have hC : g.Derives [Symbol.nonterminal C] ((b :: u₁).map Symbol.terminal) :=
          hDC.trans_produces (cnf_produces_leaf hl6 _)
        have hstep1 := hXA.trans_produces (cnf_produces_node hn6 (u₂.map Symbol.terminal))
        have hstep2 : g.Derives
            (Symbol.nonterminal B :: Symbol.nonterminal C :: u₂.map Symbol.terminal)
            (Symbol.nonterminal B :: ((b :: u₁).map Symbol.terminal ++ u₂.map Symbol.terminal)) := by
          have hc := (hC.append_right (u₂.map Symbol.terminal)).append_left [Symbol.nonterminal B]
          simpa using hc
        simpa [gnfSem, List.map_append] using hstep1.trans hstep2

/-! ### Completeness (`g.language ≤ g.toGNF.language`) -/

/-- Composition of left-spine contexts `(D, B₁)` and `(B₁, C)` into `(D, C)`. -/
private lemma toGNF_inr_trans (g : ChomskyNormalFormGrammar T) {C : g.NT} (hC : C ∈ g.gnfUsedNT) :
    ∀ (n : ℕ) {D B₁ : g.NT} {u₁ u₂ : List T},
      g.toGNF.toCFG.DerivesIn [Symbol.nonterminal (.inr (D, B₁))] (u₁.map Symbol.terminal) n →
      g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (B₁, C))] (u₂.map Symbol.terminal) →
      g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (D, C))]
        ((u₁ ++ u₂).map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D B₁ u₁ u₂ h₁ h₂
    cases n with
    | zero =>
      have heq := cfg_derivesIn_zero_eq h₁
      cases u₁ <;> simp at heq
    | succ m =>
      obtain ⟨v, hp, hrest⟩ := h₁.head_of_succ
      obtain ⟨r, hr, hrin, rfl⟩ := cfg_produces_singleton_nt hp
      simp only [GreibachNormalFormRule.output] at hrest
      obtain ⟨u, rfl, hrest'⟩ := cfg_derivesIn_terminal_cons hrest
      rcases toGNFRuleSpec_of_mem hr with
        ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨A₀, B₀, C₀, b, hn3, hl3⟩ |
        ⟨A₀, B₀, C₀, D₀, b, hn4, hl4⟩ | ⟨A₀, X₀, B₀, C₀, b, _, hn5, hl5⟩ |
        ⟨A₀, X₀, B₀, C₀, D₀, b, _, hn6, hl6⟩
      · simp at hrin
      · simp at hrin
      · simp only [GreibachNormalFormRule.input, Sum.inr.injEq, Prod.mk.injEq] at hrin
        rcases hrin with ⟨rfl, rfl⟩
        simp only [GreibachNormalFormRule.rest, List.map_nil] at hrest'
        have hu := cfg_derivesIn_nil hrest'
        subst hu
        simpa using gnf_derives_1 (mem_toGNF_r5 hC hn3 hl3) h₂
      · simp only [GreibachNormalFormRule.input, Sum.inr.injEq, Prod.mk.injEq] at hrin
        rcases hrin with ⟨rfl, rfl⟩
        simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hd_dc : g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (D₀, C₀))]
            (u.map Symbol.terminal) :=
          (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mpr ⟨m, hrest'⟩
        simpa using gnf_derives_2 (mem_toGNF_r6 hC hn4 hl4) hd_dc h₂
      · simp only [GreibachNormalFormRule.input, Sum.inr.injEq, Prod.mk.injEq] at hrin
        rcases hrin with ⟨rfl, rfl⟩
        simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hrec := ih m (Nat.lt_succ_self m) hrest' h₂
        simpa using gnf_derives_1 (mem_toGNF_r5 hC hn5 hl5) hrec
      · simp only [GreibachNormalFormRule.input, Sum.inr.injEq, Prod.mk.injEq] at hrin
        rcases hrin with ⟨rfl, rfl⟩
        simp only [GreibachNormalFormRule.rest, List.map_cons, List.map_nil] at hrest'
        have hrest_app : g.toGNF.toCFG.DerivesIn
            ([Symbol.nonterminal (.inr (D₀, C₀))] ++ [Symbol.nonterminal (.inr (X₀, A₀))])
            (u.map Symbol.terminal) m := hrest'
        obtain ⟨x, y, m₁, m₂, hxy, hx, hy, hm⟩ := hrest_app.append_split
        obtain ⟨v₁, v₂, rfl, hx_eq, hy_eq⟩ := List.map_eq_append_iff.mp hxy
        rw [← hx_eq] at hx
        rw [← hy_eq] at hy
        have hd_dc : g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (D₀, C₀))]
            (v₁.map Symbol.terminal) :=
          (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mpr ⟨m₁, hx⟩
        have hrec := ih m₂ (by omega) hy h₂
        simpa [List.append_assoc] using gnf_derives_2 (mem_toGNF_r6 hC hn6 hl6) hd_dc hrec

/-- Left-spine decomposition of any CNF parse tree into `g.toGNF` derivations. -/
private lemma parseTree_toGNF_decomp (g : ChomskyNormalFormGrammar T) :
    ∀ {C : g.NT} (p : g.parseTree C),
      (∃ b, p.yield = [b] ∧ ChomskyNormalFormRule.leaf C b ∈ g.rules) ∨
      (∃ D b u, p.yield = b :: u ∧ ChomskyNormalFormRule.leaf D b ∈ g.rules ∧
        g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (D, C))] (u.map Symbol.terminal)) := by
  intro C p
  induction p with
  | leaf b hb =>
    exact Or.inl ⟨b, rfl, hb⟩
  | @node A B₁ C₂ p₁ p₂ hnode ih₁ ih₂ =>
    have hused := node_mem_gnfUsedNT hnode
    have hBC : g.toGNF.toCFG.Derives [Symbol.nonterminal (.inr (B₁, A))]
        (p₂.yield.map Symbol.terminal) := by
      rcases ih₂ with ⟨b, hy₂, hleaf⟩ | ⟨D₂, b, u₂, hy₂, hleaf, hder₂⟩
      · rw [hy₂]
        exact gnf_derives_0 (mem_toGNF_r3 hnode hleaf)
      · rw [hy₂]
        exact gnf_derives_1 (mem_toGNF_r4 hnode hleaf) hder₂
    rcases ih₁ with ⟨a, hy₁, hleaf₁⟩ | ⟨D₁, a, u₁, hy₁, hleaf₁, hder₁⟩
    · right
      refine ⟨B₁, a, p₂.yield, ?_, hleaf₁, hBC⟩
      simp [parseTree.yield, hy₁]
    · right
      obtain ⟨n, hn⟩ := (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mp hder₁
      refine ⟨D₁, a, u₁ ++ p₂.yield, ?_, hleaf₁, toGNF_inr_trans g hused.1 n hn hBC⟩
      simp [parseTree.yield, hy₁]

/-- `g.toGNF` generates the exact same language as `g`. -/
@[simp]
public theorem toGNF_language (g : ChomskyNormalFormGrammar T) :
    g.toGNF.language = g.language := by
  ext w
  rw [← g.toGNF.toCFG_language]
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mp hw
    exact toGNF_sound_aux g n (.inl g.initial) w hn
  · intro hw
    obtain ⟨p, rfl⟩ := ChomskyNormalFormGrammar.Derives.yield hw
    rcases parseTree_toGNF_decomp g p with ⟨b, hy, hleaf⟩ | ⟨D, b, u, hy, hleaf, hder⟩
    · rw [hy]
      exact gnf_derives_0 (mem_toGNF_r1 hleaf)
    · rw [hy]
      exact gnf_derives_1 (mem_toGNF_r2 g.initial_mem_gnfUsedNT hleaf) hder

end ToGNF

end ChomskyNormalFormGrammar

/-! ## Main Greibach Normal Form Theorems -/

section MainTheorems

variable {T : Type}

/-- Every context-free language `L` (in Mathlib's `Language.IsContextFree` sense) has a
**2-Greibach Normal Form** grammar generating `L \ {[]}`. -/
public theorem exists_greibachNormalForm_of_isContextFree {L : Language T}
    (hL : L.IsContextFree) :
    ∃ G : GreibachNormalFormGrammar T,
      (∀ r ∈ G.rules, r.rest.length ≤ 2) ∧ G.language = L \ {[]} := by
  obtain ⟨g, rfl⟩ := hL
  let cnf := g.toCNF
  refine ⟨cnf.toGNF, cnf.toGNF_rest_length_le_two, ?_⟩
  rw [cnf.toGNF_language, ← ContextFreeGrammar.toCNF_correct]

/-- Every context-free language `L` (in Langlib's `is_CF` sense) has a
**2-Greibach Normal Form** grammar generating `L \ {[]}`. -/
public theorem exists_greibachNormalForm_of_is_CF {L : Language T}
    (hL : is_CF L) :
    ∃ G : GreibachNormalFormGrammar T,
      (∀ r ∈ G.rules, r.rest.length ≤ 2) ∧ G.language = L \ {[]} :=
  exists_greibachNormalForm_of_isContextFree (is_CF_iff_isContextFree.mp hL)

private lemma empty_word_is_CF : is_CF (1 : Language T) := by
  apply is_CF_via_cfg_implies_is_CF
  exact ⟨cfg_empty_word, language_of_cfg_empty_word⟩

/-- Language characterization of `is_CF` via `GreibachNormalFormGrammar`:
`L` is context-free iff `L = G.language` or `L = G.language + 1` for some GNF grammar `G`. -/
public theorem is_CF_iff_exists_greibachNormalForm {L : Language T} :
    is_CF L ↔
      ∃ G : GreibachNormalFormGrammar T, L = G.language ∨ L = G.language + 1 := by
  constructor
  · intro hL
    obtain ⟨G, _, hG⟩ := exists_greibachNormalForm_of_is_CF hL
    refine ⟨G, ?_⟩
    by_cases hnil : ([] : List T) ∈ L
    · right
      ext w
      rw [Language.mem_add, Language.mem_one, hG]
      change w ∈ L ↔ (w ∈ L ∧ w ≠ []) ∨ w = []
      by_cases hw : w = [] <;> simp_all
    · left
      ext w
      rw [hG]
      change w ∈ L ↔ w ∈ L ∧ w ≠ []
      constructor
      · intro hw
        exact ⟨hw, fun h => hnil (h ▸ hw)⟩
      · exact And.left
  · rintro ⟨G, rfl | rfl⟩
    · exact G.language_is_CF
    · exact CF_of_CF_u_CF G.language 1 ⟨G.language_is_CF, empty_word_is_CF⟩

/-- Language characterization of `Language.IsContextFree` via `GreibachNormalFormGrammar`. -/
public theorem isContextFree_iff_exists_greibachNormalForm {L : Language T} :
    L.IsContextFree ↔
      ∃ G : GreibachNormalFormGrammar T, L = G.language ∨ L = G.language + 1 := by
  rw [← is_CF_iff_isContextFree, is_CF_iff_exists_greibachNormalForm]

/-- Add an isolated start nonterminal `none` with `none → []` to a GNF grammar `G`,
yielding an unrestricted grammar in extended Greibach Normal Form generating `G.language + 1`. -/
@[reducible]
private noncomputable def extendedGreibachGrammar (G : GreibachNormalFormGrammar T) :
    grammar T where
  nt := Option G.NT
  initial := none
  rules :=
    ⟨[], none, [], []⟩ ::
      ((G.rules.toList.filterMap fun r =>
        if r.input = G.initial then
          some ⟨[], none, [],
            symbol.terminal r.first :: (r.rest.map some).map symbol.nonterminal⟩
        else none) ++
      (G.rules.toList.map fun r =>
        ⟨[], some r.input, [],
          symbol.terminal r.first :: (r.rest.map some).map symbol.nonterminal⟩))

private lemma extendedGreibachGrammar_is_extended (G : GreibachNormalFormGrammar T) :
    grammar_greibach_extended (extendedGreibachGrammar G) := by
  have hno_init : ∀ r' ∈ (extendedGreibachGrammar G).rules,
      symbol.nonterminal (extendedGreibachGrammar G).initial ∉ r'.output_string := by
    intro r' hr'
    simp only [List.mem_cons, List.mem_append, List.mem_filterMap,
      List.mem_map, Finset.mem_toList] at hr'
    rcases hr' with rfl | (⟨r₀, _, hr₀⟩ | ⟨r₀, _, rfl⟩)
    · simp
    · split_ifs at hr₀ with hEq
      cases hr₀; simp [List.mem_map]
    · simp [List.mem_map]
  intro r hr
  simp only [List.mem_cons, List.mem_append, List.mem_filterMap,
    List.mem_map, Finset.mem_toList] at hr
  rcases hr with rfl | (⟨r₀, _, hr₀⟩ | ⟨r₀, _, rfl⟩)
  · exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl, hno_init⟩⟩
  · split_ifs at hr₀ with hEq
    cases hr₀
    exact ⟨rfl, rfl, Or.inl ⟨r₀.first, r₀.rest.map some, rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inl ⟨r₀.first, r₀.rest.map some, rfl⟩⟩

private def liftExtSym {N : Type} : Symbol T N → symbol T (Option N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some A)

private def dropExtSym {N : Type} : symbol T (Option N) → List (Symbol T N)
  | .terminal a => [.terminal a]
  | .nonterminal (some A) => [.nonterminal A]
  | .nonterminal none => []

private lemma flatMap_dropExtSym_map_some {N : Type} (bs : List N) :
    ((bs.map some).map (symbol.nonterminal (T := T))).flatMap dropExtSym =
      bs.map Symbol.nonterminal := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, dropExtSym, List.singleton_append, ih]

private lemma flatMap_dropExtSym_map_terminal {N : Type} (w : List T) :
    (w.map (symbol.terminal (N := Option N))).flatMap dropExtSym =
      w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, dropExtSym, List.singleton_append, ih]

private lemma map_some_sym_derives {G : GreibachNormalFormGrammar T}
    {u v : List (Symbol T G.NT)} (h : G.toCFG.Derives u v) :
    grammar_derives (extendedGreibachGrammar G)
      (u.map liftExtSym) (v.map liftExtSym) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨r', hr', hrew⟩
    change r' ∈ G.rules.image GreibachNormalFormRule.toCFGRule at hr'
    rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ?_
    unfold grammar_transforms
    let gr : grule T (Option G.NT) :=
      ⟨[], some r.input, [],
        symbol.terminal r.first :: (r.rest.map some).map symbol.nonterminal⟩
    refine ⟨gr, ?_, p.map liftExtSym, q.map liftExtSym, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
    · simp [gr, liftExtSym]
    · simp only [gr, GreibachNormalFormRule.toCFGRule, GreibachNormalFormRule.output,
        List.map_append, List.map_cons, List.map_map, liftExtSym]
      rfl

private lemma unlift_extended_derives (G : GreibachNormalFormGrammar T)
    {u v : List (symbol T (Option G.NT))}
    (h : grammar_derives (extendedGreibachGrammar G) u v)
    (hnone : symbol.nonterminal none ∉ u) :
    symbol.nonterminal none ∉ v ∧
      G.toCFG.Derives (u.flatMap dropExtSym) (v.flatMap dropExtSym) := by
  induction h with
  | refl => exact ⟨hnone, ContextFreeGrammar.Derives.refl _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hnone_mid, hder_mid⟩
    rcases hstep with ⟨gr, hgr, p, q, rfl, rfl⟩
    simp only [List.mem_cons, List.mem_append, List.mem_filterMap,
      List.mem_map, Finset.mem_toList] at hgr
    rcases hgr with rfl | (⟨r₀, hr₀, hgr₀⟩ | ⟨r₀, hr₀, rfl⟩)
    · exfalso
      apply hnone_mid
      simp
    · split_ifs at hgr₀ with hEq
      cases hgr₀
      exfalso
      apply hnone_mid
      simp
    · refine ⟨?_, ?_⟩
      · simp only [List.mem_append, not_or] at hnone_mid ⊢
        refine ⟨⟨hnone_mid.1.1.1.1, ?_⟩, hnone_mid.2⟩
        simp [List.mem_map]
      · refine hder_mid.trans_produces ?_
        refine ⟨r₀.toCFGRule, Finset.mem_image_of_mem _ hr₀, ?_⟩
        have hparts := ContextFreeRule.rewrites_of_exists_parts r₀.toCFGRule
          (p.flatMap dropExtSym) (q.flatMap dropExtSym)
        have hout :
            (symbol.terminal r₀.first ::
              (r₀.rest.map some).map symbol.nonterminal).flatMap dropExtSym = r₀.output := by
          rw [List.flatMap_cons, flatMap_dropExtSym_map_some]
          rfl
        simp only [List.flatMap_append]
        change r₀.toCFGRule.Rewrites
          (p.flatMap dropExtSym ++ [] ++ [Symbol.nonterminal r₀.toCFGRule.input] ++ [] ++
            q.flatMap dropExtSym)
          (p.flatMap dropExtSym ++
            (symbol.terminal r₀.first ::
              (r₀.rest.map some).map symbol.nonterminal).flatMap dropExtSym ++
            q.flatMap dropExtSym)
        rw [hout, List.append_nil, List.append_nil]
        exact hparts

private lemma extendedGreibachGrammar_language (G : GreibachNormalFormGrammar T) :
    grammar_language (extendedGreibachGrammar G) = G.language + 1 := by
  ext w
  rw [Language.mem_add, Language.mem_one]
  change grammar_derives (extendedGreibachGrammar G) [symbol.nonterminal none]
      (w.map symbol.terminal) ↔ w ∈ G.language ∨ w = []
  constructor
  · intro hw
    rcases Relation.ReflTransGen.cases_head hw with heq | ⟨mid, hfirst, hrest⟩
    · cases w <;> simp at heq
    · rcases hfirst with ⟨gr, hgr, p, q, hpq, rfl⟩
      have hpq_nil : p = [] ∧ q = [] ∧ gr.input_L = [] ∧ gr.input_R = [] ∧ gr.input_N = none := by
        have hcfg := grammar_context_free_of_greibach_extended
          (extendedGreibachGrammar_is_extended G) gr hgr
        rcases hcfg with ⟨hL, hR⟩
        rw [hL, hR, List.append_nil, List.append_nil] at hpq
        cases p with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hpq
          exact ⟨rfl, hpq.2.symm, hL, hR, (symbol.nonterminal.inj hpq.1).symm⟩
        | cons x xs =>
          cases xs <;> simp at hpq
      rcases hpq_nil with ⟨rfl, rfl, _, _, hN⟩
      simp only [List.nil_append, List.append_nil] at hrest
      simp only [List.mem_cons, List.mem_append, List.mem_filterMap,
        List.mem_map, Finset.mem_toList] at hgr
      rcases hgr with rfl | (⟨r₀, hr₀, hgr₀⟩ | ⟨r₀, _, hgr₀⟩)
      · right
        rcases Relation.ReflTransGen.cases_head hrest with heq | ⟨_, ⟨_, _, p1, _, hp1, _⟩, _⟩
        · cases w <;> simp_all
        · cases p1 <;> simp at hp1
      · split_ifs at hgr₀ with hEq
        cases hgr₀
        left
        rw [← G.toCFG_language, ContextFreeGrammar.mem_language_iff]
        have hnone_out : symbol.nonterminal none ∉
            (symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal) := by
          simp [List.mem_map]
        have hun := (unlift_extended_derives G hrest hnone_out).2
        have hflat_lhs :
            (symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal).flatMap
              dropExtSym = r₀.output := by
          rw [List.flatMap_cons, flatMap_dropExtSym_map_some]
          rfl
        have hflat_rhs := flatMap_dropExtSym_map_terminal (N := G.NT) w
        change G.toCFG.Derives
          ((symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal).flatMap dropExtSym)
          ((w.map (symbol.terminal (N := Option G.NT))).flatMap dropExtSym) at hun
        rw [hflat_lhs, hflat_rhs] at hun
        have hhead : G.toCFG.Produces [Symbol.nonterminal G.initial] r₀.output := by
          rw [← hEq]
          exact ⟨r₀.toCFGRule, Finset.mem_image_of_mem _ hr₀,
            by simpa using ContextFreeRule.Rewrites.head []⟩
        exact ContextFreeGrammar.Produces.trans_derives hhead hun
      · subst hgr₀
        simp at hN
  · rintro (hw | rfl)
    · rw [← G.toCFG_language, ContextFreeGrammar.mem_language_iff] at hw
      obtain ⟨n, hn⟩ := (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mp hw
      cases n with
      | zero =>
        have heq := ChomskyNormalFormGrammar.cfg_derivesIn_zero_eq hn
        cases w <;> simp at heq
      | succ m =>
        obtain ⟨v, hp, hrest⟩ := hn.head_of_succ
        obtain ⟨r₀, hr₀, hEq, rfl⟩ := ChomskyNormalFormGrammar.cfg_produces_singleton_nt hp
        have hrest_der : G.toCFG.Derives r₀.output (w.map Symbol.terminal) :=
          (ContextFreeGrammar.derives_iff_derivesIn _ _ _).mpr ⟨m, hrest⟩
        let gr0 : grule T (Option G.NT) :=
          ⟨[], none, [], symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal⟩
        have hstep0 : grammar_transforms (extendedGreibachGrammar G)
            [symbol.nonterminal none]
            (symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal) := by
          unfold grammar_transforms
          refine ⟨gr0, ?_, [], [], rfl, by simp [gr0]⟩
          simp only [List.mem_cons, List.mem_append, List.mem_filterMap, Finset.mem_toList]
          exact Or.inr (Or.inl ⟨r₀, hr₀, if_pos hEq⟩)
        have htail := map_some_sym_derives hrest_der
        have hlhs : r₀.output.map liftExtSym =
            symbol.terminal r₀.first :: (r₀.rest.map some).map symbol.nonterminal := by
          simp only [GreibachNormalFormRule.output, List.map_cons, List.map_map, liftExtSym]
          rfl
        have hrhs : (w.map (Symbol.terminal (N := G.NT))).map liftExtSym =
            w.map symbol.terminal := by
          simp only [List.map_map]
          rfl
        rw [hlhs, hrhs] at htail
        exact Relation.ReflTransGen.head hstep0 htail
    · refine Relation.ReflTransGen.single ?_
      unfold grammar_transforms
      let gr_eps : grule T (Option G.NT) := ⟨[], none, [], []⟩
      refine ⟨gr_eps, ?_, [], [], rfl, rfl⟩
      simp [gr_eps]

/-- Every context-free language is generated by an unrestricted grammar in extended
Greibach Normal Form (`grammar_greibach_extended`), and vice versa. -/
public theorem is_CF_iff_grammar_greibach_extended {L : Language T} :
    is_CF L ↔ ∃ g : grammar T, grammar_greibach_extended g ∧ grammar_language g = L := by
  constructor
  · intro hL
    obtain ⟨G, rfl | rfl⟩ := is_CF_iff_exists_greibachNormalForm.mp hL
    · exact ⟨G.toGrammar, grammar_greibach_extended_of_greibach G.toGrammar_greibach,
        G.toGrammar_language⟩
    · exact ⟨extendedGreibachGrammar G, extendedGreibachGrammar_is_extended G,
        extendedGreibachGrammar_language G⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, grammar_context_free_of_greibach_extended hg, rfl⟩

end MainTheorems

end
