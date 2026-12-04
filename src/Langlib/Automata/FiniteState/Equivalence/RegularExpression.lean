module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteState.Definition
public import Langlib.Classes.Regular.Definition
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Option
import Langlib.Automata.FiniteState.Equivalence.Regular
import Langlib.Classes.Regular.Closure.Concatenation
import Langlib.Classes.Regular.Closure.Homomorphism
import Langlib.Classes.Regular.Closure.Star
import Langlib.Classes.Regular.Examples.TopBot
import Langlib.Grammars.RightRegular.UnrestrictedCharacterization
@[expose]
public section

/-!
# Kleene's Theorem: Regular Expressions, Finite Automata, and Right-Regular Grammars

This file formalizes **Kleene's Theorem**, establishing the equivalence between regular
expressions (`RegularExpression`), deterministic/nondeterministic finite automata (`DFA`, `NFA`),
Mathlib's `Language.IsRegular`, and right-regular grammars (`RG_grammar` / `is_RG`).

## Proof overview

* **Regex → Regular (`matches'_isRegular`, `matches'_is_RG`)**:
  Structural induction on `P : RegularExpression T` using closure of `Language.IsRegular` under
  `0`, `1`, `{[a]}`, union (`+`), concatenation (`*`), and Kleene star (`∗`). To obtain
  `is_RG P.matches'` over an *arbitrary* (possibly infinite) alphabet `T` without `[Fintype T]`,
  we restrict `P` to the finite subtype of characters appearing in `P`, convert to an `RG_grammar`
  over that finite alphabet, and map terminals back into `T`.
* **NFA / DFA / RG → Regex (McNaughton–Yamada state elimination)**:
  We define `regexBetween step S k i j` over `Fin n` states and a finite terminal set `S : Finset T`
  by recursion on the intermediate state bound `k : ℕ`, and prove that its language equals
  `{ w | BoundedRun step S k i j w }` — the words labeling runs from `i` to `j` using symbols in
  `S` whose strictly internal states all have index `< k`.
  - Over `[Fintype T]`, taking `S = Finset.univ` converts any finite-state NFA/DFA to an equivalent
    regular expression (`exists_regex_of_DFA`, `is_Regex_iff_isRegular`, `is_Regex_iff_is_DFA`,
    `Regex_eq_DFA_Class`).
  - Over *arbitrary* `T`, every `g : RG_grammar T` mentions only finitely many terminals
    `g.terminalFinset`; applying state elimination to `NFA_of_RG g` over `g.terminalFinset` yields
    `is_Regex_iff_is_RG` and `Regex_eq_RG` unconditionally.
-/

open Classical Computability

section Definitions

variable {T : Type}

/-- A language is regular-expression-definable if it is matched by some `RegularExpression`. -/
public def is_Regex (L : Language T) : Prop :=
  ∃ P : RegularExpression T, P.matches' = L

/-- The class of languages definable by regular expressions. -/
public def Regex : Set (Language T) :=
  Set.ofPred is_Regex

end Definitions

/-! ## Part 1: Regular Expressions → Regular Languages and Right-Regular Grammars -/

section RegexToRegular

namespace RegularExpression

/-- Every language matched by a regular expression is `Language.IsRegular` (accepted by a finite
DFA), over an arbitrary alphabet `T`. -/
public theorem matches'_isRegular {T : Type} (P : RegularExpression T) :
    P.matches'.IsRegular := by
  induction P with
  | zero =>
    exact Language.isRegular_bot
  | epsilon =>
    exact Language.isRegular_epsilon
  | char a =>
    exact Language.isRegular_singleton_letter a
  | plus P Q ihP ihQ =>
    exact ihP.add ihQ
  | comp P Q ihP ihQ =>
    exact ihP.mul' ihQ
  | star P ihP =>
    exact ihP.kstar'

/-- List of terminal symbols occurring in a regular expression. -/
public def charList {T : Type} : RegularExpression T → List T
  | 0 => []
  | 1 => []
  | char a => [a]
  | P + Q => P.charList ++ Q.charList
  | P * Q => P.charList ++ Q.charList
  | star P => P.charList

/-- Lift a regular expression `P` into the subtype `{ a : T // a ∈ S }` of a superset `S` of its
characters. -/
public def restrictChars {T : Type} :
    (P : RegularExpression T) → {S : Set T} → (∀ a ∈ P.charList, a ∈ S) →
      RegularExpression { a : T // a ∈ S }
  | 0, _, _ => 0
  | 1, _, _ => 1
  | char a, _, h => char ⟨a, h a (by simp [charList])⟩
  | P + Q, _, h =>
    P.restrictChars (fun x hx => h x (by simp [charList, hx])) +
    Q.restrictChars (fun x hx => h x (by simp [charList, hx]))
  | P * Q, _, h =>
    P.restrictChars (fun x hx => h x (by simp [charList, hx])) *
    Q.restrictChars (fun x hx => h x (by simp [charList, hx]))
  | star P, _, h =>
    star (P.restrictChars (fun x hx => h x hx))

@[simp]
public theorem map_val_restrictChars {T : Type} (P : RegularExpression T) {S : Set T}
    (h : ∀ a ∈ P.charList, a ∈ S) :
    (P.restrictChars h).map Subtype.val = P := by
  induction P with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ =>
    change map Subtype.val _ + map Subtype.val _ = P + Q
    rw [ihP, ihQ]
  | comp P Q ihP ihQ =>
    change map Subtype.val _ * map Subtype.val _ = P * Q
    rw [ihP, ihQ]
  | star P ihP =>
    change star (map Subtype.val _) = star P
    rw [ihP]

end RegularExpression

/-! ### Mapping Terminals in Right-Regular Grammars -/

/-- Map terminal symbols in a grammar `symbol` while leaving nonterminals unchanged. -/
public def symbol.mapTerm {T₁ T₂ N : Type} (f : T₁ → T₂) : symbol T₁ N → symbol T₂ N
  | .terminal a => .terminal (f a)
  | .nonterminal A => .nonterminal A

@[simp]
private lemma symbol_mapTerm_terminal {T₁ T₂ N : Type} (f : T₁ → T₂) (a : T₁) :
    symbol.mapTerm f (symbol.terminal a : symbol T₁ N) = symbol.terminal (f a) :=
  rfl

@[simp]
private lemma symbol_mapTerm_nonterminal {T₁ T₂ N : Type} (f : T₁ → T₂) (A : N) :
    symbol.mapTerm f (symbol.nonterminal A : symbol T₁ N) = symbol.nonterminal A :=
  rfl

private lemma symbol_mapTerm_eq_nonterminal_iff {T₁ T₂ N : Type} {f : T₁ → T₂}
    {x : symbol T₁ N} {A : N} :
    symbol.mapTerm f x = symbol.nonterminal A ↔ x = symbol.nonterminal A := by
  cases x <;> simp [symbol.mapTerm]

private lemma list_map_symbol_mapTerm_eq_map_terminal {T₁ T₂ N : Type} {f : T₁ → T₂}
    {s : List (symbol T₁ N)} {w : List T₂}
    (h : s.map (symbol.mapTerm f) = List.map symbol.terminal w) :
    ∃ w₀ : List T₁, s = List.map symbol.terminal w₀ ∧ List.map f w₀ = w := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases w with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases x with
      | terminal a =>
        simp only [symbol_mapTerm_terminal, symbol.terminal.injEq] at h
        obtain ⟨w₀, rfl, rfl⟩ := ih h.2
        exact ⟨a :: w₀, rfl, by simp [h.1]⟩
      | nonterminal A =>
        simp at h

/-- Map terminal symbols in a right-regular production rule. -/
public def RG_rule.map {T₁ T₂ N : Type} (f : T₁ → T₂) : RG_rule T₁ N → RG_rule T₂ N
  | .cons A a B => .cons A (f a) B
  | .single A a => .single A (f a)
  | .epsilon A => .epsilon A

@[simp]
private lemma RG_rule_map_lhs {T₁ T₂ N : Type} (f : T₁ → T₂) (r : RG_rule T₁ N) :
    (r.map f).lhs = r.lhs := by
  cases r <;> rfl

@[simp]
private lemma RG_rule_map_output {T₁ T₂ N : Type} (f : T₁ → T₂) (r : RG_rule T₁ N) :
    (r.map f).output = r.output.map (symbol.mapTerm f) := by
  cases r <;> rfl

/-- Map terminal symbols in a right-regular grammar. -/
@[reducible]
public def RG_grammar.map {T₁ T₂ : Type} (f : T₁ → T₂) (g : RG_grammar T₁) : RG_grammar T₂ where
  nt := g.nt
  initial := g.initial
  rules := g.rules.map (RG_rule.map f)

private lemma RG_derives_map_forward {T₁ T₂ : Type} (f : T₁ → T₂) (g : RG_grammar T₁)
    {s₁ s₂ : List (symbol T₁ g.nt)} (h : RG_derives g s₁ s₂) :
    RG_derives (g.map f) (s₁.map (symbol.mapTerm f)) (s₂.map (symbol.mapTerm f)) := by
  induction h with
  | refl => exact RG_deri_self _
  | tail _ hstep ih =>
    obtain ⟨r, hr, u, v, rfl, rfl⟩ := hstep
    refine RG_deri_of_deri_tran ih ⟨r.map f, List.mem_map_of_mem hr,
      u.map (symbol.mapTerm f), v.map (symbol.mapTerm f), ?_, ?_⟩
    · simp [List.append_assoc, RG_rule_map_lhs]
    · simp [List.append_assoc, RG_rule_map_output]

private lemma RG_derives_map_backward {T₁ T₂ : Type} (f : T₁ → T₂) (g : RG_grammar T₁)
    {s₁ : List (symbol T₁ g.nt)} {s₂ : List (symbol T₂ g.nt)}
    (h : RG_derives (g.map f) (s₁.map (symbol.mapTerm f)) s₂) :
    ∃ s₂₀ : List (symbol T₁ g.nt),
      RG_derives g s₁ s₂₀ ∧ s₂ = s₂₀.map (symbol.mapTerm f) := by
  induction h with
  | refl => exact ⟨s₁, RG_deri_self g, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨s₀, hder₀, rfl⟩ := ih
    obtain ⟨r', hr', u, v, hu, rfl⟩ := hstep
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have hu' : s₀.map (symbol.mapTerm f) = u ++ (symbol.nonterminal r.lhs :: v) := by
      simpa [List.append_assoc, RG_rule_map_lhs] using hu
    obtain ⟨u₀, rest₀, rfl, rfl, hrest⟩ := List.map_eq_append_iff.mp hu'
    rcases rest₀ with _ | ⟨x, v₀⟩
    · simp at hrest
    · simp only [List.map_cons, List.cons.injEq] at hrest
      have hx : x = symbol.nonterminal r.lhs :=
        symbol_mapTerm_eq_nonterminal_iff.mp hrest.1
      subst hx
      rcases hrest with ⟨_, rfl⟩
      refine ⟨u₀ ++ r.output ++ v₀,
        RG_deri_of_deri_tran hder₀ ⟨r, hr, u₀, v₀, by simp [List.append_assoc], rfl⟩, ?_⟩
      simp [List.append_assoc, RG_rule_map_output]

/-- Mapping terminals in an `RG_grammar` maps its generated language via `Language.map`. -/
public theorem RG_grammar.language_map {T₁ T₂ : Type} (f : T₁ → T₂) (g : RG_grammar T₁) :
    RG_language (g.map f) = Language.map f (RG_language g) := by
  ext w
  constructor
  · intro hw
    have hw' : RG_derives (g.map f)
        ([symbol.nonterminal g.initial].map (symbol.mapTerm f))
        (List.map symbol.terminal w) := hw
    obtain ⟨s₀, hder₀, hs₀⟩ := RG_derives_map_backward f g hw'
    obtain ⟨w₀, rfl, rfl⟩ := list_map_symbol_mapTerm_eq_map_terminal hs₀.symm
    exact ⟨w₀, hder₀, rfl⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    have h := RG_derives_map_forward f g hw₀
    change RG_derives (g.map f) [symbol.nonterminal g.initial]
      (List.map symbol.terminal (List.map f w₀))
    simpa [symbol.mapTerm, List.map_map, Function.comp_def] using h

/-- Right-regular languages are closed under arbitrary symbol maps (over arbitrary alphabets). -/
public theorem is_RG_map {T₁ T₂ : Type} (f : T₁ → T₂) {L : Language T₁} (hL : is_RG L) :
    is_RG (Language.map f L) := by
  obtain ⟨g, rfl⟩ := is_RG_implies_is_RG_via_rg hL
  exact is_RG_via_rg_implies_is_RG ⟨g.map f, g.language_map f⟩

namespace RegularExpression

/-- Every language matched by a regular expression is generated by a right-regular grammar (`is_RG`),
over an *arbitrary* alphabet `T` (without requiring `[Fintype T]`). -/
public theorem matches'_is_RG {T : Type} (P : RegularExpression T) :
    is_RG P.matches' := by
  let S : Finset T := P.charList.toFinset
  let P₀ : RegularExpression { a : T // a ∈ S } :=
    P.restrictChars (S := (S : Set T)) (fun a ha => Finset.mem_coe.mpr (List.mem_toFinset.mpr ha))
  have hP₀_reg : P₀.matches'.IsRegular := P₀.matches'_isRegular
  have hP₀_rg : is_RG P₀.matches' := is_RG_of_isRegular hP₀_reg
  have hmap : Language.map Subtype.val P₀.matches' = P.matches' := by
    rw [← matches'_map, map_val_restrictChars]
  rw [← hmap]
  exact is_RG_map Subtype.val hP₀_rg

end RegularExpression

public theorem isRegular_of_is_Regex {T : Type} {L : Language T} (h : is_Regex L) :
    L.IsRegular := by
  obtain ⟨P, rfl⟩ := h
  exact P.matches'_isRegular

public theorem is_RG_of_is_Regex {T : Type} {L : Language T} (h : is_Regex L) :
    is_RG L := by
  obtain ⟨P, rfl⟩ := h
  exact P.matches'_is_RG

end RegexToRegular

/-! ## Part 2: McNaughton–Yamada State Elimination (NFA / DFA / RG → Regex) -/

section StateElimination

variable {T : Type}

/-- Sum of a list of regular expressions. -/
public def RegularExpression.listSum : List (RegularExpression T) → RegularExpression T
  | [] => 0
  | P :: Ps => P + listSum Ps

@[simp]
public theorem RegularExpression.mem_matches'_listSum (Ps : List (RegularExpression T))
    (w : List T) :
    w ∈ (RegularExpression.listSum Ps).matches' ↔ ∃ P ∈ Ps, w ∈ P.matches' := by
  induction Ps with
  | nil => simp [listSum]
  | cons P Ps ih =>
    change w ∈ P.matches' ∨ w ∈ (listSum Ps).matches' ↔ _
    simp [ih]

/-- Noncomputable sum of regular expressions indexed by a `Finset`. -/
public noncomputable def RegularExpression.finsetSum {ι : Type*} (I : Finset ι)
    (f : ι → RegularExpression T) : RegularExpression T :=
  RegularExpression.listSum (I.toList.map f)

@[simp]
public theorem RegularExpression.mem_matches'_finsetSum {ι : Type*} (I : Finset ι)
    (f : ι → RegularExpression T) (w : List T) :
    w ∈ (RegularExpression.finsetSum I f).matches' ↔ ∃ i ∈ I, w ∈ (f i).matches' := by
  simp [finsetSum]

/-- `BoundedRun step S k i j w` holds when `w` labels a transition run of `step` from state `i` to
state `j` using only symbols from `S`, such that every strictly internal state visited along the
run has index `< k`. -/
public inductive BoundedRun {n : ℕ} (step : Fin n → T → Set (Fin n)) (S : Finset T) (k : ℕ) :
    Fin n → Fin n → List T → Prop
  | nil (i : Fin n) : BoundedRun step S k i i []
  | single {i j : Fin n} {a : T} (ha : a ∈ S) (hstep : j ∈ step i a) :
      BoundedRun step S k i j [a]
  | cons {i m j : Fin n} {a : T} {w : List T}
      (ha : a ∈ S) (hstep : m ∈ step i a) (hm : m.val < k) (hw : w ≠ [])
      (hrest : BoundedRun step S k m j w) :
      BoundedRun step S k i j (a :: w)

namespace BoundedRun

public theorem nil_iff {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T} {k : ℕ}
    {i j : Fin n} :
    BoundedRun step S k i j [] ↔ i = j := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil i

public theorem mono {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {i j : Fin n} {w : List T} (h : BoundedRun step S k₁ i j w) :
    BoundedRun step S k₂ i j w := by
  induction h with
  | nil i => exact .nil i
  | single ha hstep => exact .single ha hstep
  | cons ha hstep hm hw _ ih => exact .cons ha hstep (Nat.lt_of_lt_of_le hm hk) hw ih

/-- Concatenating two `k`-bounded runs meeting at a state `q` with `q.val < k` produces a
`k`-bounded run. -/
public theorem append {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T} {k : ℕ}
    {i q j : Fin n} {u v : List T} (hq : q.val < k)
    (h₁ : BoundedRun step S k i q u) (h₂ : BoundedRun step S k q j v) :
    BoundedRun step S k i j (u ++ v) := by
  induction h₁ with
  | nil _ =>
    simpa using h₂
  | single ha hstep =>
    rcases eq_or_ne v [] with rfl | hv
    · obtain rfl := nil_iff.mp h₂
      simpa using BoundedRun.single ha hstep
    · exact BoundedRun.cons ha hstep hq hv h₂
  | cons ha hstep hm hw _ ih =>
    have hwv : _ ++ v ≠ [] := fun h => hw (List.append_eq_nil_iff.mp h).1
    exact BoundedRun.cons ha hstep hm hwv (ih hq h₂)

/-- Prepending a single step `i —a→ m` with `m.val < k` to any `k`-bounded run `m →* j` (possibly
empty) yields a `k`-bounded run. -/
public theorem cons_general {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T} {k : ℕ}
    {i m j : Fin n} {a : T} {w : List T}
    (ha : a ∈ S) (hstep : m ∈ step i a) (hm : m.val < k)
    (hrest : BoundedRun step S k m j w) :
    BoundedRun step S k i j (a :: w) := by
  rcases eq_or_ne w [] with rfl | hw
  · obtain rfl := nil_iff.mp hrest
    exact .single ha hstep
  · exact .cons ha hstep hm hw hrest

/-- Iterated concatenation along a Kleene star list of `k`-bounded loops at `q` (when `q.val < k`). -/
public theorem flatten_star {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T} {k : ℕ}
    {q : Fin n} (hq : q.val < k) {ws : List (List T)}
    (hws : ∀ y ∈ ws, BoundedRun step S k q q y) :
    BoundedRun step S k q q ws.flatten := by
  induction ws with
  | nil => exact .nil q
  | cons y ys ih =>
    rw [List.flatten_cons]
    exact append hq (hws y List.mem_cons_self)
      (ih fun z hz => hws z (List.mem_cons_of_mem y hz))

end BoundedRun

/-- **McNaughton–Yamada state-elimination regular expression**: `regexBetween step S k i j` matches
all runs from `i` to `j` over symbols in `S` whose internal states have index `< k`. -/
public noncomputable def regexBetween {n : ℕ} (step : Fin n → T → Set (Fin n)) (S : Finset T) :
    ℕ → Fin n → Fin n → RegularExpression T
  | 0, i, j =>
      (if i = j then 1 else 0) +
      RegularExpression.finsetSum S (fun a => if j ∈ step i a then RegularExpression.char a else 0)
  | k + 1, i, j =>
      if hk : k < n then
        let q : Fin n := ⟨k, hk⟩
        let R := regexBetween step S k
        R i j + R i q * (R q q).star * R q j
      else
        regexBetween step S k i j

/-- The language of all `k`-bounded runs from `i` to `j` over symbols in `S`. -/
public def boundedRunLang {n : ℕ} (step : Fin n → T → Set (Fin n)) (S : Finset T)
    (k : ℕ) (i j : Fin n) : Language T :=
  Set.ofPred (BoundedRun step S k i j)

@[simp]
public theorem mem_boundedRunLang {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T}
    {k : ℕ} {i j : Fin n} {w : List T} :
    w ∈ boundedRunLang step S k i j ↔ BoundedRun step S k i j w :=
  Iff.rfl

/-- Decomposition of a `(k + 1)`-bounded run into either a `k`-bounded run or a path visiting
`q = ⟨k, hk⟩` internally (`u` into `q`, a star loop at `q`, and `v` out of `q`). -/
private lemma boundedRun_succ_decomp {n : ℕ} {step : Fin n → T → Set (Fin n)} {S : Finset T}
    {k : ℕ} (hk : k < n) {i j : Fin n} {w : List T}
    (h : BoundedRun step S (k + 1) i j w) :
    let q : Fin n := ⟨k, hk⟩
    BoundedRun step S k i j w ∨
      w ∈ boundedRunLang step S k i q *
          (boundedRunLang step S k q q)∗ *
          boundedRunLang step S k q j := by
  intro q
  induction h with
  | nil i =>
    exact Or.inl (.nil i)
  | single ha hstep =>
    exact Or.inl (.single ha hstep)
  | @cons i m j a w' ha hstep hm hw hrest ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm_lt | hm_eq
    · rcases ih with ih_left | ih_right
      · exact Or.inl (.cons ha hstep hm_lt hw ih_left)
      · rw [Language.mem_mul] at ih_right
        rcases ih_right with ⟨umid, hum, v, hv, rfl⟩
        rw [Language.mem_mul] at hum
        rcases hum with ⟨u, hu, mid, hmid, rfl⟩
        rw [Language.mem_mul]
        refine Or.inr ⟨a :: u ++ mid, Language.mem_mul.mpr ⟨a :: u, ?_, mid, hmid, rfl⟩, v, hv, ?_⟩
        · exact BoundedRun.cons_general ha hstep hm_lt hu
        · simp [List.cons_append, List.append_assoc]
    · have hmq : m = q := Fin.ext hm_eq
      subst hmq
      have ha_step : [a] ∈ boundedRunLang step S k i q := .single ha hstep
      rcases ih with ih_left | ih_right
      · rw [Language.mem_mul]
        exact Or.inr ⟨[a], Language.mem_mul.mpr
          ⟨[a], ha_step, [], Language.mem_kstar.mpr ⟨[], rfl, by simp⟩, by simp⟩, w', ih_left, rfl⟩
      · rw [Language.mem_mul] at ih_right
        rcases ih_right with ⟨umid, hum, v, hv, rfl⟩
        rw [Language.mem_mul] at hum
        rcases hum with ⟨u, hu, mid, hmid, rfl⟩
        rw [Language.mem_kstar] at hmid
        rcases hmid with ⟨ws, rfl, hws⟩
        have hmid' : u ++ ws.flatten ∈ (boundedRunLang step S k q q)∗ := by
          rw [Language.mem_kstar]
          refine ⟨u :: ws, List.flatten_cons.symm, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hu
          · exact hws y hy'
        rw [Language.mem_mul]
        refine Or.inr ⟨[a] ++ (u ++ ws.flatten),
          Language.mem_mul.mpr ⟨[a], ha_step, u ++ ws.flatten, hmid', rfl⟩,
          v, hv, ?_⟩
        simp [List.append_assoc]

/-- Exact word-level characterization of `regexBetween`: `w` matches `regexBetween step S k i j`
if and only if `BoundedRun step S k i j w`. -/
public theorem mem_matches'_regexBetween {n : ℕ} (step : Fin n → T → Set (Fin n)) (S : Finset T)
    (k : ℕ) (i j : Fin n) (w : List T) :
    w ∈ (regexBetween step S k i j).matches' ↔ BoundedRun step S k i j w := by
  induction k generalizing i j w with
  | zero =>
    simp only [regexBetween, RegularExpression.matches'_add, Language.mem_add,
      RegularExpression.mem_matches'_finsetSum]
    constructor
    · rintro (h0 | ⟨a, ha, hstep⟩)
      · split_ifs at h0 with hij
        · subst hij
          have hw : w = [] := h0
          subst hw
          exact .nil i
        · cases h0
      · split_ifs at hstep with hj
        · have hw : w = [a] := hstep
          subst hw
          exact .single ha hj
        · cases hstep
    · intro h
      cases h with
      | nil _ =>
        left
        simp
      | single ha hstep =>
        right
        exact ⟨_, ha, by rw [if_pos hstep]; rfl⟩
      | cons _ _ hm _ _ =>
        exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [regexBetween]
    split_ifs with hk
    · let q : Fin n := ⟨k, hk⟩
      change w ∈ (regexBetween step S k i j).matches' +
        (regexBetween step S k i q).matches' *
          ((regexBetween step S k q q).matches')∗ *
          (regexBetween step S k q j).matches' ↔ _
      have hset_iq : (regexBetween step S k i q).matches' = boundedRunLang step S k i q :=
        Set.ext (ih i q)
      have hset_qq : (regexBetween step S k q q).matches' = boundedRunLang step S k q q :=
        Set.ext (ih q q)
      have hset_qj : (regexBetween step S k q j).matches' = boundedRunLang step S k q j :=
        Set.ext (ih q j)
      rw [Language.mem_add]
      constructor
      · rintro (hleft | hright)
        · exact ((ih i j w).mp hleft).mono (Nat.le_succ k)
        · rw [hset_iq, hset_qq, hset_qj, Language.mem_mul] at hright
          rcases hright with ⟨umid, hum, v, hv, rfl⟩
          rw [Language.mem_mul] at hum
          rcases hum with ⟨u, hu, mid, hmid, rfl⟩
          rw [Language.mem_kstar] at hmid
          rcases hmid with ⟨ws, rfl, hws⟩
          have hq_lt : q.val < k + 1 := Nat.lt_succ_self k
          have hu' : BoundedRun step S (k + 1) i q u :=
            BoundedRun.mono (Nat.le_succ k) hu
          have hmid' : BoundedRun step S (k + 1) q q ws.flatten :=
            BoundedRun.flatten_star hq_lt fun y hy => BoundedRun.mono (Nat.le_succ k) (hws y hy)
          have hv' : BoundedRun step S (k + 1) q j v :=
            BoundedRun.mono (Nat.le_succ k) hv
          exact BoundedRun.append hq_lt (BoundedRun.append hq_lt hu' hmid') hv'
      · intro h
        rcases boundedRun_succ_decomp hk h with hleft | hright
        · exact Or.inl ((ih i j w).mpr hleft)
        · right
          rwa [hset_iq, hset_qq, hset_qj]
    · constructor
      · intro h
        exact ((ih i j w).mp h).mono (Nat.le_succ k)
      · intro h
        refine (ih i j w).mpr ?_
        induction h with
        | nil i => exact .nil i
        | single ha hstep => exact .single ha hstep
        | @cons i m j a w' ha hstep _ hw _ ih_run =>
          exact .cons ha hstep (Nat.lt_of_lt_of_le m.isLt (Nat.le_of_not_lt hk)) hw ih_run

/-- Exact language characterization of `regexBetween step S k i j`. -/
public theorem matches'_regexBetween {n : ℕ} (step : Fin n → T → Set (Fin n)) (S : Finset T)
    (k : ℕ) (i j : Fin n) :
    (regexBetween step S k i j).matches' = boundedRunLang step S k i j :=
  Set.ext (mem_matches'_regexBetween step S k i j)

/-- At `k = n`, `BoundedRun M.step S n i j w` is equivalent to `j ∈ M.evalFrom {i} w` with all
symbols of `w` in `S`. -/
public theorem boundedRun_top_iff_mem_evalFrom {n : ℕ} (M : NFA T (Fin n)) (S : Finset T)
    (i j : Fin n) (w : List T) :
    BoundedRun M.step S n i j w ↔ j ∈ M.evalFrom {i} w ∧ ∀ a ∈ w, a ∈ S := by
  induction w generalizing i with
  | nil =>
    simp [BoundedRun.nil_iff, eq_comm]
  | cons a ws ih =>
    rcases ws with _ | ⟨b, ws'⟩
    · constructor
      · intro h
        cases h with
        | single ha hstep =>
          simpa using ⟨hstep, ha⟩
        | cons _ _ _ hw _ =>
          exact absurd rfl hw
      · rintro ⟨hstep, ha⟩
        exact .single (ha a List.mem_cons_self) (by simpa using hstep)
    · constructor
      · intro h
        cases h with
        | cons ha hstep _ _ hrest =>
          obtain ⟨heval, hall⟩ := (ih _).mp hrest
          refine ⟨?_, ?_⟩
          · rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
            exact ⟨_, hstep, heval⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hall x hx'
      · rintro ⟨heval, hall⟩
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at heval
        obtain ⟨m, hm_step, hm_eval⟩ := heval
        have hrest : BoundedRun M.step S n m j (b :: ws') :=
          (ih m).mpr ⟨hm_eval, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩
        exact .cons (hall a List.mem_cons_self) hm_step m.isLt (List.cons_ne_nil b ws') hrest

private lemma nfa_evalFrom_mem_finset {σ : Type*} (M : NFA T σ) (S : Finset T)
    (hsupp : ∀ s a t, t ∈ M.step s a → a ∈ S) :
    ∀ {w : List T} {U : Set σ} {q : σ}, q ∈ M.evalFrom U w → ∀ a ∈ w, a ∈ S
  | [], _, _, _, _, ha => absurd ha List.not_mem_nil
  | a :: ws, U, q, hq, x, hx => by
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists] at hq
    obtain ⟨m, hm, hq'⟩ := hq
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨s, _, hs⟩ := NFA.mem_stepSet.mp hm
      exact hsupp s x m hs
    · exact nfa_evalFrom_mem_finset M S hsupp hq' x hx'

/-- Reindexing an NFA along a state equivalence. -/
private def NFA.reindexState {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) (M : NFA T σ₁) : NFA T σ₂ where
  step q a := e '' M.step (e.symm q) a
  start := e '' M.start
  accept := e '' M.accept

private lemma NFA.stepSet_reindexState {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) (M : NFA T σ₁)
    (U : Set σ₁) (a : T) :
    (NFA.reindexState e M).stepSet (e '' U) a = e '' (M.stepSet U a) := by
  ext q₂
  simp only [NFA.mem_stepSet, NFA.reindexState, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, t, ht, rfl⟩
    rw [e.symm_apply_apply] at ht
    exact ⟨t, ⟨s, hs, ht⟩, rfl⟩
  · rintro ⟨t, ⟨s, hs, ht⟩, rfl⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, t, by simpa [e.symm_apply_apply] using ht, rfl⟩

private lemma NFA.evalFrom_reindexState {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) (M : NFA T σ₁)
    (U : Set σ₁) (w : List T) :
    (NFA.reindexState e M).evalFrom (e '' U) w = e '' (M.evalFrom U w) := by
  induction w generalizing U with
  | nil => rfl
  | cons a ws ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, NFA.stepSet_reindexState, ih]

private lemma NFA.accepts_reindexState {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) (M : NFA T σ₁) :
    (NFA.reindexState e M).accepts = M.accepts := by
  ext w
  rw [NFA.mem_accepts, NFA.mem_accepts]
  have hstart : (NFA.reindexState e M).start = e '' M.start := rfl
  have hacc : (NFA.reindexState e M).accept = e '' M.accept := rfl
  rw [hstart, hacc, NFA.evalFrom_reindexState]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq_acc, rfl⟩, q', hq'_eval, heq⟩
    exact ⟨q, hq_acc, e.injective heq ▸ hq'_eval⟩
  · rintro ⟨q, hq_acc, hq_eval⟩
    exact ⟨e q, ⟨q, hq_acc, rfl⟩, q, hq_eval, rfl⟩

/-- Every `Fin n`-state NFA whose transitions only use symbols in `S : Finset T` is equivalent to
a regular expression. -/
public theorem exists_regex_of_NFA_fin {n : ℕ} (M : NFA T (Fin n)) (S : Finset T)
    (hsupp : ∀ i a j, j ∈ M.step i a → a ∈ S) :
    ∃ P : RegularExpression T, P.matches' = M.accepts := by
  refine ⟨RegularExpression.finsetSum Finset.univ fun i =>
    if i ∈ M.start then
      RegularExpression.finsetSum Finset.univ fun j =>
        if j ∈ M.accept then regexBetween M.step S n i j else 0
    else 0, ?_⟩
  ext w
  simp only [RegularExpression.mem_matches'_finsetSum, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hi_start
    · rw [RegularExpression.mem_matches'_finsetSum] at hi
      obtain ⟨j, _, hj⟩ := hi
      split_ifs at hj with hj_acc
      · have hrun := (mem_matches'_regexBetween M.step S n i j w).mp hj
        obtain ⟨heval, _⟩ := (boundedRun_top_iff_mem_evalFrom M S i j w).mp hrun
        exact ⟨j, hj_acc, NFA.mem_evalFrom_iff_exists.mpr ⟨i, hi_start, heval⟩⟩
      · cases hj
    · cases hi
  · rintro ⟨j, hj_acc, hj_eval⟩
    obtain ⟨i, hi_start, hi_eval⟩ := NFA.mem_evalFrom_iff_exists.mp hj_eval
    have hall : ∀ a ∈ w, a ∈ S := nfa_evalFrom_mem_finset M S hsupp hi_eval
    have hrun : BoundedRun M.step S n i j w :=
      (boundedRun_top_iff_mem_evalFrom M S i j w).mpr ⟨hi_eval, hall⟩
    refine ⟨i, ?_⟩
    rw [if_pos hi_start, RegularExpression.mem_matches'_finsetSum]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [if_pos hj_acc, mem_matches'_regexBetween]
    exact hrun

/-- Every finite-state NFA whose transitions are supported on a finite terminal set `S : Finset T`
is equivalent to a regular expression. -/
public theorem exists_regex_of_NFA_supported {σ : Type*} [Fintype σ] (M : NFA T σ) (S : Finset T)
    (hsupp : ∀ s a t, t ∈ M.step s a → a ∈ S) :
    ∃ P : RegularExpression T, P.matches' = M.accepts := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hsupp' : ∀ i a j, j ∈ (NFA.reindexState e M).step i a → a ∈ S := by
    rintro i a _ ⟨t, ht, rfl⟩
    exact hsupp (e.symm i) a t ht
  obtain ⟨P, hP⟩ := exists_regex_of_NFA_fin (NFA.reindexState e M) S hsupp'
  exact ⟨P, hP.trans (NFA.accepts_reindexState e M)⟩

end StateElimination

/-! ## Part 3: Kleene's Theorem over Finite and Arbitrary Alphabets -/

section FiniteAlphabet

variable {T : Type} [Fintype T]

/-- Over a finite alphabet, every finite-state NFA is equivalent to a regular expression. -/
public theorem exists_regex_of_NFA {σ : Type*} [Fintype σ] (M : NFA T σ) :
    ∃ P : RegularExpression T, P.matches' = M.accepts :=
  exists_regex_of_NFA_supported M Finset.univ fun _ a _ _ => Finset.mem_univ a

/-- Over a finite alphabet, every finite-state DFA is equivalent to a regular expression. -/
public theorem exists_regex_of_DFA {σ : Type*} [Fintype σ] (M : DFA T σ) :
    ∃ P : RegularExpression T, P.matches' = M.accepts := by
  obtain ⟨P, hP⟩ := exists_regex_of_NFA M.toNFA
  exact ⟨P, hP.trans (DFA.toNFA_correct M)⟩

/-- **Kleene's Theorem (`Language.IsRegular`)**: over a finite alphabet, regular expressions define
precisely the `Language.IsRegular` languages. -/
public theorem is_Regex_iff_isRegular {L : Language T} :
    is_Regex L ↔ L.IsRegular := by
  constructor
  · exact isRegular_of_is_Regex
  · rintro ⟨σ, _, M, rfl⟩
    exact exists_regex_of_DFA M

/-- **Kleene's Theorem (`is_DFA`)**: over a finite alphabet, regular expressions define precisely
the `DFA`-recognizable languages. -/
public theorem is_Regex_iff_is_DFA {L : Language T} :
    is_Regex L ↔ is_DFA L :=
  is_Regex_iff_isRegular

/-- Over a finite alphabet, the class `Regex` equals `DFA.Class`. -/
public theorem Regex_eq_DFA_Class :
    (Regex : Set (Language T)) = DFA.Class := by
  ext L
  exact is_Regex_iff_is_DFA

end FiniteAlphabet

section ArbitraryAlphabet

variable {T : Type}

/-- Terminals occurring in a single right-regular rule. -/
public def RG_rule.terminals {N : Type} : RG_rule T N → List T
  | .cons _ a _ => [a]
  | .single _ a => [a]
  | .epsilon _ => []

/-- Finite set of all terminal symbols occurring in the rules of an `RG_grammar`. -/
public noncomputable def RG_grammar.terminalFinset (g : RG_grammar T) : Finset T :=
  (g.rules.flatMap RG_rule.terminals).toFinset

public theorem RG_grammar.cons_terminal_mem (g : RG_grammar T) {A B : g.nt} {a : T}
    (hr : RG_rule.cons A a B ∈ g.rules) :
    a ∈ g.terminalFinset := by
  simp only [terminalFinset, List.mem_toFinset, List.mem_flatMap]
  exact ⟨RG_rule.cons A a B, hr, by simp [RG_rule.terminals]⟩

public theorem RG_grammar.single_terminal_mem (g : RG_grammar T) {A : g.nt} {a : T}
    (hr : RG_rule.single A a ∈ g.rules) :
    a ∈ g.terminalFinset := by
  simp only [terminalFinset, List.mem_toFinset, List.mem_flatMap]
  exact ⟨RG_rule.single A a, hr, by simp [RG_rule.terminals]⟩

private lemma NFA_of_RG_step_mem_terminalFinset (g : RG_grammar T)
    (s : Option g.FinNT) (a : T) (t : Option g.FinNT)
    (ht : t ∈ (NFA_of_RG g).step s a) :
    a ∈ g.terminalFinset := by
  cases s with
  | none =>
    simp at ht
  | some A =>
    dsimp only [NFA_of_RG] at ht
    rcases ht with ⟨B, hB, _⟩ | hsingle
    · exact g.cons_terminal_mem hB
    · split_ifs at hsingle with hs
      · exact g.single_terminal_mem hs
      · simp at hsingle

/-- Every right-regular grammar over an *arbitrary* alphabet `T` is equivalent to a regular
expression. -/
public theorem exists_regex_of_RG_grammar (g : RG_grammar T) :
    ∃ P : RegularExpression T, P.matches' = RG_language g := by
  obtain ⟨P, hP⟩ := exists_regex_of_NFA_supported (NFA_of_RG g) g.terminalFinset
    (NFA_of_RG_step_mem_terminalFinset g)
  exact ⟨P, hP.trans (NFA_of_RG_accepts g)⟩

/-- **Kleene's Theorem (`is_RG`, unconditional)**: over *any* alphabet `T` (finite or infinite),
a language is matched by a regular expression if and only if it is generated by a right-regular
grammar. -/
public theorem is_Regex_iff_is_RG {L : Language T} :
    is_Regex L ↔ is_RG L := by
  constructor
  · exact is_RG_of_is_Regex
  · intro h
    obtain ⟨g, rfl⟩ := is_RG_implies_is_RG_via_rg h
    exact exists_regex_of_RG_grammar g

/-- **Unconditional Class Equality (`Regex = RG`)**: over *any* alphabet `T`, the class of
regular-expression languages equals the class of right-regular grammar languages. -/
public theorem Regex_eq_RG :
    (Regex : Set (Language T)) = RG := by
  ext L
  exact is_Regex_iff_is_RG

end ArbitraryAlphabet
