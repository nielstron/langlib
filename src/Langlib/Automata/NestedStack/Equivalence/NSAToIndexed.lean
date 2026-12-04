module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.NestedStack.Definition
public import Langlib.Classes.Indexed.Definition
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
@[expose]
public section

/-! # Nested Stack Automaton to Indexed Grammar

This file proves the automaton-to-grammar direction of Aho's Equivalence Theorem (1969):
every language recognized by a one-way nested stack automaton via empty-stack acceptance is
an indexed language (`is_NSA L → is_Indexed L`).

## Construction Overview

Given `M : NSA Q T S`, we build an `IndexedGrammar T` (`nsaToGrammar M`) whose flag alphabet
is `StackScanSym S` (encoding the read-only nested-stack suffix strictly below the active
stack frame or reading head) and whose nonterminals `NT Q S` summarize the three canonical
excursion shapes of an NSA computation:
- `NT.below p q`: starting strictly inside a stack (`prev ≠ topMarker`) scanning the head of
  flag stack `σ`, consume input until the very first step that moves `up` onto `prev` in
  state `q` (leaving `σ` intact due to Aho's upward barrier at `$`).
- `NT.popTop Z p q`: starting at the top of a stack (`[$, ↑ sym Z, ...σ...]`), consume input
  until `Z` is net-popped for the first time in state `q`.
- `NT.emptyBot p q`: starting at an empty stack (`[$, ↑ ¢, ...σ...]`), consume input until
  `destroyStack q` erases `[$, ¢]`.
- `NT.popRev γ_rev p q` and `NT.frame γ p q`: chain `popTop` across pushed symbol lists
  `γ_rev.reverse` and across newly created embedded stacks `[$, γ..., ¢]`.

Soundness (`Grammar → NSA`) is proved via compositional continuation semantics `SemNT`
without leftmost-derivation or parse-tree induction. Completeness (`NSA → Grammar`) is
proved by strong induction on the exact step count `n` of accepting runs `ReachesIn n`.
-/

namespace NSAToIndexed

open NSA IndexedGrammar

noncomputable section

/-! ### Grammar Nonterminals, Flags, and List Helpers -/

/-- Nonterminals of the indexed grammar constructed from `M : NSA Q T S`. -/
public inductive NT (Q S : Type) where
  | start : NT Q S
  | below : Q → Q → NT Q S
  | popTop : S → Q → Q → NT Q S
  | popRev : List S → Q → Q → NT Q S
  | emptyBot : Q → Q → NT Q S
  | frame : List S → Q → Q → NT Q S

/-- Convert a flag stack `σ : List (StackScanSym S)` into concrete `StackToken S` cells. -/
public def toTokens {S : Type} (σ : List (StackScanSym S)) : List (StackToken S) :=
  σ.map StackScanSym.toToken

@[simp]
public theorem toTokens_nil {S : Type} : toTokens ([] : List (StackScanSym S)) = [] := rfl

@[simp]
public theorem toTokens_cons {S : Type} (s : StackScanSym S) (σ : List (StackScanSym S)) :
    toTokens (s :: σ) = s.toToken :: toTokens σ := rfl

@[simp]
public theorem toTokens_append {S : Type} (σ₁ σ₂ : List (StackScanSym S)) :
    toTokens (σ₁ ++ σ₂) = toTokens σ₁ ++ toTokens σ₂ :=
  List.map_append

/-- Optional terminal symbol as a 0- or 1-element `IRhsSymbol` list. -/
public def optToRhs {T N F : Type} : Option T → List (IRhsSymbol T N F)
  | none => []
  | some a => [.terminal a]

/-- All suffixes of a list (used to close `popRev` rules under tail peeling). -/
public def allSuffixes {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: allSuffixes xs

public theorem self_mem_allSuffixes {α : Type} (xs : List α) :
    xs ∈ allSuffixes xs := by
  cases xs <;> simp [allSuffixes]

public theorem tail_mem_allSuffixes {α : Type} {x : α} {xs l : List α}
    (h : x :: xs ∈ allSuffixes l) : xs ∈ allSuffixes l := by
  induction l with
  | nil =>
      simp [allSuffixes] at h
  | cons y ys ih =>
      simp only [allSuffixes, List.mem_cons] at h ⊢
      rcases h with heq | hsub
      · cases heq
        exact Or.inr (self_mem_allSuffixes xs)
      · exact Or.inr (ih hsub)

section Construction

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

public def univQ : List Q := Finset.univ.toList
public def univS : List S := Finset.univ.toList
public def univOptT : List (Option T) := Finset.univ.toList
public def univScan : List (StackScanSym S) := Finset.univ.toList

private theorem mem_univQ (q : Q) : q ∈ (univQ : List Q) := by
  simp [univQ]

private theorem mem_univS (Z : S) : Z ∈ (univS : List S) := by
  simp [univS]

private theorem mem_univOptT (a? : Option T) : a? ∈ (univOptT : List (Option T)) := by
  simp [univOptT]

private theorem mem_univScan (s : StackScanSym S) : s ∈ (univScan : List (StackScanSym S)) := by
  simp [univScan]

public def actList (M : NSA Q T S) (q : Q) (a? : Option T) (s : StackScanSym S) :
    List (NSAAction Q S) :=
  (M.finite q a? s).toFinset.toList

private theorem mem_actList (M : NSA Q T S) {q : Q} {a? : Option T} {s : StackScanSym S}
    {act : NSAAction Q S} :
    act ∈ actList M q a? s ↔ act ∈ M.transitions q a? s := by
  simp [actList]

/-- Finite list of all `initStack` lists (plus `[M.start_symbol]`) occurring in `M`. -/
public def frameLists (M : NSA Q T S) : List (List S) :=
  [M.start_symbol] ::
    ((univQ : List Q).flatMap fun p =>
      (univOptT : List (Option T)).flatMap fun a? =>
        (univS : List S).flatMap fun Z =>
          (actList M p a? (.sym Z)).flatMap fun act =>
            match act with
            | .createStack _ init => [init]
            | _ => [])

private theorem start_mem_frameLists (M : NSA Q T S) :
    [M.start_symbol] ∈ frameLists M := by
  simp [frameLists]

private theorem create_mem_frameLists (M : NSA Q T S) {p p₁ : Q} {a? : Option T}
    {Z : S} {γ : List S}
    (htr : NSAAction.createStack p₁ γ ∈ M.transitions p a? (.sym Z)) :
    γ ∈ frameLists M := by
  unfold frameLists
  apply List.mem_cons_of_mem
  rw [List.mem_flatMap]
  refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a?, mem_univOptT a?, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨Z, mem_univS Z, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨.createStack p₁ γ, (mem_actList M).mpr htr, by simp⟩

/-- Finite list of all `push` lists occurring in `M`. -/
public def pushLists (M : NSA Q T S) : List (List S) :=
  (univQ : List Q).flatMap fun p =>
    (univOptT : List (Option T)).flatMap fun a? =>
      (univS : List S).flatMap fun Z =>
        (actList M p a? (.sym Z)).flatMap fun act =>
          match act with
          | .pushdown _ push => [push]
          | _ => []

private theorem push_mem_pushLists (M : NSA Q T S) {p p' : Q} {a? : Option T}
    {Z : S} {push : List S}
    (htr : NSAAction.pushdown p' push ∈ M.transitions p a? (.sym Z)) :
    push ∈ pushLists M := by
  unfold pushLists
  rw [List.mem_flatMap]
  refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a?, mem_univOptT a?, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨Z, mem_univS Z, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨.pushdown p' push, (mem_actList M).mpr htr, by simp⟩

/-- All reversed lists (and all their suffixes) needed by `NT.popRev`. -/
public def revLists (M : NSA Q T S) : List (List S) :=
  ((frameLists M ++ pushLists M).map List.reverse).flatMap allSuffixes

private theorem reverse_mem_revLists_of_frame (M : NSA Q T S) {γ : List S}
    (h : γ ∈ frameLists M) : γ.reverse ∈ revLists M := by
  unfold revLists
  rw [List.mem_flatMap]
  refine ⟨γ.reverse, List.mem_map.mpr ⟨γ, List.mem_append_left _ h, rfl⟩,
    self_mem_allSuffixes _⟩

private theorem reverse_mem_revLists_of_push (M : NSA Q T S) {push : List S}
    (h : push ∈ pushLists M) : push.reverse ∈ revLists M := by
  unfold revLists
  rw [List.mem_flatMap]
  refine ⟨push.reverse, List.mem_map.mpr ⟨push, List.mem_append_right _ h, rfl⟩,
    self_mem_allSuffixes _⟩

private theorem tail_mem_revLists (M : NSA Q T S) {Z : S} {rest : List S}
    (h : Z :: rest ∈ revLists M) : rest ∈ revLists M := by
  unfold revLists at h ⊢
  rw [List.mem_flatMap] at h ⊢
  obtain ⟨base, hbase, hsub⟩ := h
  exact ⟨base, hbase, tail_mem_allSuffixes hsub⟩

/-! ### Production Rules of `nsaToGrammar M` -/

public abbrev GSym (Q T S : Type) := IRhsSymbol T (NT Q S) (StackScanSym S)
public abbrev GRule (Q T S : Type) := IRule T (NT Q S) (StackScanSym S)

public def startRules (M : NSA Q T S) : List (GRule Q T S) :=
  (univQ : List Q).map fun q_f =>
    ⟨.start, none, [.nonterminal (.frame [M.start_symbol] M.initial_state q_f) none]⟩

public def frameRules (M : NSA Q T S) : List (GRule Q T S) :=
  (frameLists M).flatMap fun γ =>
    (univQ : List Q).flatMap fun p =>
      (univQ : List Q).flatMap fun q =>
        (univQ : List Q).map fun r =>
          ⟨.frame γ p q, none,
            [.nonterminal (.popRev γ.reverse p r) (some .botMarker),
             .nonterminal (.emptyBot r q) none]⟩

public def popRevNilRules : List (GRule Q T S) :=
  (univQ : List Q).map fun p =>
    ⟨.popRev [] p p, none, []⟩

public def popRevConsRules (M : NSA Q T S) : List (GRule Q T S) :=
  (revLists M).flatMap fun γ_rev =>
    match γ_rev with
    | [] => []
    | Z_bot :: rest_rev =>
        (univQ : List Q).flatMap fun p =>
          (univQ : List Q).flatMap fun q =>
            (univQ : List Q).map fun r =>
              ⟨.popRev (Z_bot :: rest_rev) p q, none,
                [.nonterminal (.popRev rest_rev p r) (some (.sym Z_bot)),
                 .nonterminal (.popTop Z_bot r q) none]⟩

public def emptyBotRulesForAction (p : Q) (a? : Option T) (act : NSAAction Q S) :
    List (GRule Q T S) :=
  match act with
  | .destroyStack q =>
      [⟨.emptyBot p q, none, optToRhs a?⟩]
  | .readMove p' .stay =>
      (univQ : List Q).map fun q =>
        ⟨.emptyBot p q, none, optToRhs a? ++ [.nonterminal (.emptyBot p' q) none]⟩
  | .readMove p₁ .down =>
      (univQ : List Q).flatMap fun p₂ =>
        (univQ : List Q).map fun q =>
          ⟨.emptyBot p q, none,
            optToRhs a? ++
              [.nonterminal (.below p₁ p₂) none, .nonterminal (.emptyBot p₂ q) none]⟩
  | _ => []

public def emptyBotRules (M : NSA Q T S) : List (GRule Q T S) :=
  (univQ : List Q).flatMap fun p =>
    (univOptT : List (Option T)).flatMap fun a? =>
      (actList M p a? .botMarker).flatMap (emptyBotRulesForAction p a?)

public def popTopRulesForAction (Z : S) (p : Q) (a? : Option T) (act : NSAAction Q S) :
    List (GRule Q T S) :=
  match act with
  | .pushdown p' push =>
      (univQ : List Q).map fun q =>
        ⟨.popTop Z p q, none, optToRhs a? ++ [.nonterminal (.popRev push.reverse p' q) none]⟩
  | .readMove p' .stay =>
      (univQ : List Q).map fun q =>
        ⟨.popTop Z p q, none, optToRhs a? ++ [.nonterminal (.popTop Z p' q) none]⟩
  | .readMove p₁ .down =>
      (univQ : List Q).flatMap fun p₂ =>
        (univQ : List Q).map fun q =>
          ⟨.popTop Z p q, none,
            optToRhs a? ++
              [.nonterminal (.below p₁ p₂) none, .nonterminal (.popTop Z p₂ q) none]⟩
  | .createStack p₁ γ =>
      (univQ : List Q).flatMap fun p₂ =>
        (univQ : List Q).map fun q =>
          ⟨.popTop Z p q, none,
            optToRhs a? ++
              [.nonterminal (.frame γ p₁ p₂) none, .nonterminal (.popTop Z p₂ q) none]⟩
  | _ => []

public def popTopRules (M : NSA Q T S) : List (GRule Q T S) :=
  (univS : List S).flatMap fun Z =>
    (univQ : List Q).flatMap fun p =>
      (univOptT : List (Option T)).flatMap fun a? =>
        (actList M p a? (.sym Z)).flatMap (popTopRulesForAction Z p a?)

public def belowRulesForAction (tok : StackScanSym S) (p : Q) (a? : Option T)
    (act : NSAAction Q S) : List (GRule Q T S) :=
  match act with
  | .readMove q .up =>
      [⟨.below p q, some tok, optToRhs a?⟩]
  | .readMove p' .stay =>
      (univQ : List Q).map fun q =>
        ⟨.below p q, some tok, optToRhs a? ++ [.nonterminal (.below p' q) (some tok)]⟩
  | .readMove p₁ .down =>
      (univQ : List Q).flatMap fun p₂ =>
        (univQ : List Q).map fun q =>
          ⟨.below p q, some tok,
            optToRhs a? ++
              [.nonterminal (.below p₁ p₂) none, .nonterminal (.below p₂ q) (some tok)]⟩
  | .createStack p₁ γ =>
      match tok with
      | .sym Z =>
          (univQ : List Q).flatMap fun p₂ =>
            (univQ : List Q).map fun q =>
              ⟨.below p q, some (.sym Z),
                optToRhs a? ++
                  [.nonterminal (.frame γ p₁ p₂) none,
                   .nonterminal (.below p₂ q) (some (.sym Z))]⟩
      | .botMarker => []
  | _ => []

public def belowRules (M : NSA Q T S) : List (GRule Q T S) :=
  (univScan : List (StackScanSym S)).flatMap fun tok =>
    (univQ : List Q).flatMap fun p =>
      (univOptT : List (Option T)).flatMap fun a? =>
        (actList M p a? tok).flatMap (belowRulesForAction tok p a?)

/-- The indexed grammar equivalent to `M : NSA Q T S`. -/
public def nsaToGrammar (M : NSA Q T S) : IndexedGrammar T where
  nt := NT Q S
  flag := StackScanSym S
  initial := .start
  rules :=
    startRules M ++ frameRules M ++ popRevNilRules ++ popRevConsRules M ++
      emptyBotRules M ++ popTopRules M ++ belowRules M

/-! ### Soundness (`(nsaToGrammar M).Generates w → w ∈ M.acceptsByEmptyStack`) -/

/-- Denotational continuation semantics of each nonterminal of `nsaToGrammar M`. -/
private def SemNT (M : NSA Q T S) : NT Q S → List (StackScanSym S) → List T → Prop
  | .start, σ, u =>
      σ = [] → u ∈ M.acceptsByEmptyStack
  | .below p q, σ, u =>
      ∀ (prev : StackToken S), prev ≠ .topMarker →
        ∀ (baseLeft : List (StackToken S)) (x : List T),
          M.Reaches ⟨p, u ++ x, prev :: baseLeft, toTokens σ⟩
            ⟨q, x, baseLeft, prev :: toTokens σ⟩
  | .popTop Z p q, σ, u =>
      ∀ (baseLeft : List (StackToken S)) (x : List T),
        M.Reaches ⟨p, u ++ x, .topMarker :: baseLeft, .sym Z :: toTokens σ⟩
          ⟨q, x, .topMarker :: baseLeft, toTokens σ⟩
  | .popRev γ_rev p q, σ, u =>
      ∀ (baseLeft : List (StackToken S)) (x : List T),
        M.Reaches ⟨p, u ++ x, .topMarker :: baseLeft, γ_rev.reverse.map .sym ++ toTokens σ⟩
          ⟨q, x, .topMarker :: baseLeft, toTokens σ⟩
  | .emptyBot p q, σ, u =>
      ∀ (baseLeft : List (StackToken S)) (x : List T),
        M.Reaches ⟨p, u ++ x, .topMarker :: baseLeft, .botMarker :: toTokens σ⟩
          (afterDestroy q x baseLeft (toTokens σ))
  | .frame γ p q, σ, u =>
      ∀ (baseLeft : List (StackToken S)) (x : List T),
        M.Reaches ⟨p, u ++ x, .topMarker :: baseLeft, γ.map .sym ++ .botMarker :: toTokens σ⟩
          (afterDestroy q x baseLeft (toTokens σ))

private def SemSym (M : NSA Q T S) : (nsaToGrammar M).ISym → List T → Prop
  | .terminal a, u => u = [a]
  | .indexed A σ, u => SemNT M A σ u

private def SemForm (M : NSA Q T S) : List (nsaToGrammar M).ISym → List T → Prop
  | [], u => u = []
  | s :: rest, u => ∃ u₁ u₂, u = u₁ ++ u₂ ∧ SemSym M s u₁ ∧ SemForm M rest u₂

private theorem semForm_append (M : NSA Q T S)
    {xs ys : List (nsaToGrammar M).ISym} {u : List T} :
    SemForm M (xs ++ ys) u ↔
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧ SemForm M xs u₁ ∧ SemForm M ys u₂ := by
  induction xs generalizing u with
  | nil =>
      simp only [List.nil_append, SemForm]
      exact ⟨fun h => ⟨[], u, rfl, rfl, h⟩, fun ⟨_, _, rfl, rfl, h⟩ => h⟩
  | cons s xs ih =>
      simp only [List.cons_append, SemForm]
      constructor
      · rintro ⟨u₁, u_rest, rfl, hs, hrest⟩
        obtain ⟨u₂, u₃, rfl, hxs, hys⟩ := ih.mp hrest
        exact ⟨u₁ ++ u₂, u₃, by simp [List.append_assoc], ⟨u₁, u₂, rfl, hs, hxs⟩, hys⟩
      · rintro ⟨u₁₂, u₃, rfl, ⟨u₁, u₂, rfl, hs, hxs⟩, hys⟩
        exact ⟨u₁, u₂ ++ u₃, by simp [List.append_assoc], hs, ih.mpr ⟨u₂, u₃, rfl, hxs, hys⟩⟩

private theorem semForm_map_terminal (M : NSA Q T S) (w : List T) :
    SemForm M (w.map ISym.terminal) w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ⟨[a], w, rfl, rfl, ih⟩

private theorem expandRhs_optToRhs_append (M : NSA Q T S) (a? : Option T)
    (rest : List (GSym Q T S)) (σ : List (StackScanSym S)) :
    (nsaToGrammar M).expandRhs (optToRhs a? ++ rest) σ =
      (optToList a?).map ISym.terminal ++ (nsaToGrammar M).expandRhs rest σ := by
  cases a? <;> rfl

private theorem semForm_optToRhs_append (M : NSA Q T S) (a? : Option T)
    (rest : List (GSym Q T S)) (σ : List (StackScanSym S)) {u : List T}
    (h : SemForm M ((nsaToGrammar M).expandRhs (optToRhs a? ++ rest) σ) u) :
    ∃ u_rest, u = optToList a? ++ u_rest ∧
      SemForm M ((nsaToGrammar M).expandRhs rest σ) u_rest := by
  rw [expandRhs_optToRhs_append] at h
  cases a? with
  | none =>
      exact ⟨u, rfl, h⟩
  | some a =>
      simp only [optToList, List.map, List.singleton_append, SemForm, SemSym] at h
      rcases h with ⟨u₁, u_rest, rfl, rfl, hrest⟩
      exact ⟨u_rest, rfl, hrest⟩

/-- A `below` excursion cannot succeed on an empty flag stack `[]` because no transition
can fire when `right = []`. -/
private theorem semNT_below_ne_nil (M : NSA Q T S) {p₁ p₂ : Q}
    {σ : List (StackScanSym S)} {u : List T}
    (h : SemNT M (.below p₁ p₂) σ u) : σ ≠ [] := by
  intro hnil
  subst hnil
  have hrun := h .botMarker (by simp) [] []
  have heq := reaches_empty_right hrun
  simp at heq

private theorem rule_sound (M : NSA Q T S) {r : GRule Q T S}
    (hr : r ∈ (nsaToGrammar M).rules) {σ : List (StackScanSym S)} {u : List T}
    (hform : SemForm M ((nsaToGrammar M).expandRhs r.rhs σ) u) :
    SemNT M r.lhs (match r.consume with | none => σ | some f => f :: σ) u := by
  unfold nsaToGrammar at hr
  simp only [List.mem_append] at hr
  rcases hr with (((((h_start | h_frame) | h_popNil) | h_popCons) | h_empBot) | h_popTop) | h_below
  · -- 1. `startRules`
    unfold startRules at h_start
    obtain ⟨q_f, _, rfl⟩ := List.mem_map.mp h_start
    simp only [expandRhs, List.map, SemForm, SemSym] at hform
    rcases hform with ⟨u₁, u₂, rfl, hframe, rfl⟩
    rw [List.append_nil]
    intro hσ
    subst hσ
    have hrun := hframe [] []
    simp only [List.append_nil, List.map, toTokens_nil, afterDestroy] at hrun
    exact ⟨q_f, hrun⟩
  · -- 2. `frameRules`
    unfold frameRules at h_frame
    simp only [List.mem_flatMap, List.mem_map] at h_frame
    rcases h_frame with ⟨γ, _, p, _, q, _, r, _, rfl⟩
    simp only [expandRhs, List.map, SemForm, SemSym] at hform
    rcases hform with ⟨u₁, u₂₃, rfl, hpop, u₂, u₃, rfl, hemp, rfl⟩
    rw [List.append_nil]
    intro baseLeft x
    have h₁ := hpop baseLeft (u₂ ++ x)
    simp only [List.reverse_reverse] at h₁
    have h₂ := hemp baseLeft x
    rw [List.append_assoc]
    exact h₁.trans h₂
  · -- 3. `popRevNilRules`
    unfold popRevNilRules at h_popNil
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h_popNil
    simp only [expandRhs, List.map, SemForm] at hform
    subst hform
    intro baseLeft x
    exact Reaches.refl _
  · -- 4. `popRevConsRules`
    unfold popRevConsRules at h_popCons
    rw [List.mem_flatMap] at h_popCons
    rcases h_popCons with ⟨γ_rev, _, hmem⟩
    cases γ_rev with
    | nil => simp at hmem
    | cons Z_bot rest_rev =>
        simp only [List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨p, _, q, _, r, _, rfl⟩
        simp only [expandRhs, List.map, SemForm, SemSym] at hform
        rcases hform with ⟨u₁, u₂₃, rfl, hrest, u₂, u₃, rfl, htop, rfl⟩
        rw [List.append_nil]
        intro baseLeft x
        have h₁ := hrest baseLeft (u₂ ++ x)
        have h₂ := htop baseLeft x
        simp only [List.reverse_cons, List.map_append, List.map, List.append_assoc,
          List.singleton_append]
        exact h₁.trans h₂
  · -- 5. `emptyBotRules`
    unfold emptyBotRules at h_empBot
    simp only [List.mem_flatMap] at h_empBot
    rcases h_empBot with ⟨p, _, a?, _, act, hact_mem, hrule⟩
    have htr := (mem_actList M).mp hact_mem
    cases act with
    | pushdown _ _ => simp [emptyBotRulesForAction] at hrule
    | createStack _ _ => simp [emptyBotRulesForAction] at hrule
    | destroyStack q =>
        simp [emptyBotRulesForAction] at hrule
        subst hrule
        dsimp only at hform
        rw [← List.append_nil (optToRhs a?)] at hform
        obtain ⟨u_rest, rfl, hnil_form⟩ := semForm_optToRhs_append M a? [] σ hform
        simp [expandRhs] at hnil_form
        subst hnil_form
        rw [List.append_nil]
        intro baseLeft x
        apply Reaches.single
        rw [reaches₁_iff_exists_action]
        exact ⟨.botMarker, toTokens σ, a?, x, .destroyStack q, rfl, rfl, htr, rfl⟩
    | readMove next dir =>
        cases dir with
        | up => simp [emptyBotRulesForAction] at hrule
        | stay =>
            simp only [emptyBotRulesForAction, List.mem_map] at hrule
            rcases hrule with ⟨q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂, rfl, hemp, rfl⟩
            rw [List.append_nil]
            intro baseLeft x
            have h₁ : M.Reaches₁
                ⟨p, (optToList a? ++ u₁) ++ x, .topMarker :: baseLeft, .botMarker :: toTokens σ⟩
                ⟨next, u₁ ++ x, .topMarker :: baseLeft, .botMarker :: toTokens σ⟩ := by
              rw [reaches₁_iff_exists_action]
              exact ⟨.botMarker, toTokens σ, a?, u₁ ++ x, .readMove next .stay,
                rfl, by simp [List.append_assoc], htr, rfl⟩
            exact (Reaches.single h₁).trans (hemp baseLeft x)
        | down =>
            simp only [emptyBotRulesForAction, List.mem_flatMap, List.mem_map] at hrule
            rcases hrule with ⟨p₂, _, q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂₃, rfl, hbelow, u₂, u₃, rfl, hemp, rfl⟩
            rw [List.append_nil]
            have hσ_ne := semNT_below_ne_nil M hbelow
            rcases σ with _ | ⟨hd_s, tl_s⟩
            · exact False.elim (hσ_ne rfl)
            · intro baseLeft x
              have h₁ : M.Reaches₁
                  ⟨p, (optToList a? ++ (u₁ ++ u₂)) ++ x, .topMarker :: baseLeft,
                    .botMarker :: toTokens (hd_s :: tl_s)⟩
                  ⟨next, u₁ ++ (u₂ ++ x), .botMarker :: .topMarker :: baseLeft,
                    toTokens (hd_s :: tl_s)⟩ := by
                rw [reaches₁_iff_exists_action]
                refine ⟨.botMarker, hd_s.toToken :: toTokens tl_s, a?, u₁ ++ (u₂ ++ x),
                  .readMove next .down, rfl, by simp [List.append_assoc], htr, rfl⟩
              have h₂ := hbelow .botMarker (by simp) (.topMarker :: baseLeft) (u₂ ++ x)
              have h₃ := hemp baseLeft x
              exact ((Reaches.single h₁).trans h₂).trans h₃
  · -- 6. `popTopRules`
    unfold popTopRules at h_popTop
    simp only [List.mem_flatMap] at h_popTop
    rcases h_popTop with ⟨Z, _, p, _, a?, _, act, hact_mem, hrule⟩
    have htr := (mem_actList M).mp hact_mem
    cases act with
    | destroyStack _ => simp [popTopRulesForAction] at hrule
    | pushdown p' push =>
        simp only [popTopRulesForAction, List.mem_map] at hrule
        rcases hrule with ⟨q, _, rfl⟩
        obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
        simp only [expandRhs, List.map, SemForm, SemSym] at hrest
        rcases hrest with ⟨u₁, u₂, rfl, hpopRev, rfl⟩
        rw [List.append_nil]
        intro baseLeft x
        have h₁ : M.Reaches₁
            ⟨p, (optToList a? ++ u₁) ++ x, .topMarker :: baseLeft, .sym Z :: toTokens σ⟩
            ⟨p', u₁ ++ x, .topMarker :: baseLeft, push.map .sym ++ toTokens σ⟩ := by
          rw [reaches₁_iff_exists_action]
          exact ⟨.sym Z, toTokens σ, a?, u₁ ++ x, .pushdown p' push,
            rfl, by simp [List.append_assoc], htr, rfl⟩
        have h₂ := hpopRev baseLeft x
        simp only [List.reverse_reverse] at h₂
        exact (Reaches.single h₁).trans h₂
    | readMove next dir =>
        cases dir with
        | up => simp [popTopRulesForAction] at hrule
        | stay =>
            simp only [popTopRulesForAction, List.mem_map] at hrule
            rcases hrule with ⟨q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂, rfl, hpop, rfl⟩
            rw [List.append_nil]
            intro baseLeft x
            have h₁ : M.Reaches₁
                ⟨p, (optToList a? ++ u₁) ++ x, .topMarker :: baseLeft, .sym Z :: toTokens σ⟩
                ⟨next, u₁ ++ x, .topMarker :: baseLeft, .sym Z :: toTokens σ⟩ := by
              rw [reaches₁_iff_exists_action]
              exact ⟨.sym Z, toTokens σ, a?, u₁ ++ x, .readMove next .stay,
                rfl, by simp [List.append_assoc], htr, rfl⟩
            exact (Reaches.single h₁).trans (hpop baseLeft x)
        | down =>
            simp only [popTopRulesForAction, List.mem_flatMap, List.mem_map] at hrule
            rcases hrule with ⟨p₂, _, q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂₃, rfl, hbelow, u₂, u₃, rfl, hpop, rfl⟩
            rw [List.append_nil]
            have hσ_ne := semNT_below_ne_nil M hbelow
            rcases σ with _ | ⟨hd_s, tl_s⟩
            · exact False.elim (hσ_ne rfl)
            · intro baseLeft x
              have h₁ : M.Reaches₁
                  ⟨p, (optToList a? ++ (u₁ ++ u₂)) ++ x, .topMarker :: baseLeft,
                    .sym Z :: toTokens (hd_s :: tl_s)⟩
                  ⟨next, u₁ ++ (u₂ ++ x), .sym Z :: .topMarker :: baseLeft,
                    toTokens (hd_s :: tl_s)⟩ := by
                rw [reaches₁_iff_exists_action]
                exact ⟨.sym Z, hd_s.toToken :: toTokens tl_s, a?, u₁ ++ (u₂ ++ x),
                  .readMove next .down, rfl, by simp [List.append_assoc], htr, rfl⟩
              have h₂ := hbelow (.sym Z) (by simp) (.topMarker :: baseLeft) (u₂ ++ x)
              have h₃ := hpop baseLeft x
              exact ((Reaches.single h₁).trans h₂).trans h₃
    | createStack p₁ γ =>
        simp only [popTopRulesForAction, List.mem_flatMap, List.mem_map] at hrule
        rcases hrule with ⟨p₂, _, q, _, rfl⟩
        obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
        simp only [expandRhs, List.map, SemForm, SemSym] at hrest
        rcases hrest with ⟨u₁, u₂₃, rfl, hframe, u₂, u₃, rfl, hpop, rfl⟩
        rw [List.append_nil]
        intro baseLeft x
        have h₁ : M.Reaches₁
            ⟨p, (optToList a? ++ (u₁ ++ u₂)) ++ x, .topMarker :: baseLeft,
              .sym Z :: toTokens σ⟩
            ⟨p₁, u₁ ++ (u₂ ++ x), .topMarker :: .sym Z :: .topMarker :: baseLeft,
              γ.map .sym ++ .botMarker :: toTokens σ⟩ := by
          rw [reaches₁_iff_exists_action]
          exact ⟨.sym Z, toTokens σ, a?, u₁ ++ (u₂ ++ x), .createStack p₁ γ,
            rfl, by simp [List.append_assoc], htr, rfl⟩
        have h₂ := hframe (.sym Z :: .topMarker :: baseLeft) (u₂ ++ x)
        simp only [afterDestroy] at h₂
        have h₃ := hpop baseLeft x
        exact ((Reaches.single h₁).trans h₂).trans h₃
  · -- 7. `belowRules`
    unfold belowRules at h_below
    simp only [List.mem_flatMap] at h_below
    rcases h_below with ⟨tok, _, p, _, a?, _, act, hact_mem, hrule⟩
    have htr := (mem_actList M).mp hact_mem
    cases act with
    | pushdown _ _ => simp [belowRulesForAction] at hrule
    | destroyStack _ => simp [belowRulesForAction] at hrule
    | readMove next dir =>
        cases dir with
        | up =>
            simp [belowRulesForAction] at hrule
            subst hrule
            dsimp only at hform
            rw [← List.append_nil (optToRhs a?)] at hform
            obtain ⟨u_rest, rfl, hnil_form⟩ := semForm_optToRhs_append M a? [] σ hform
            simp [expandRhs] at hnil_form
            subst hnil_form
            rw [List.append_nil]
            intro prev hprev baseLeft x
            apply Reaches.single
            rw [reaches₁_iff_exists_action]
            refine ⟨tok, toTokens σ, a?, x, .readMove next .up, rfl, rfl, htr, ?_⟩
            cases prev <;> simp [applyAction] at hprev ⊢
        | stay =>
            simp only [belowRulesForAction, List.mem_map] at hrule
            rcases hrule with ⟨q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂, rfl, hbelow, rfl⟩
            rw [List.append_nil]
            intro prev hprev baseLeft x
            have h₁ : M.Reaches₁
                ⟨p, (optToList a? ++ u₁) ++ x, prev :: baseLeft, toTokens (tok :: σ)⟩
                ⟨next, u₁ ++ x, prev :: baseLeft, toTokens (tok :: σ)⟩ := by
              rw [reaches₁_iff_exists_action]
              exact ⟨tok, toTokens σ, a?, u₁ ++ x, .readMove next .stay,
                rfl, by simp [List.append_assoc], htr, rfl⟩
            exact (Reaches.single h₁).trans (hbelow prev hprev baseLeft x)
        | down =>
            simp only [belowRulesForAction, List.mem_flatMap, List.mem_map] at hrule
            rcases hrule with ⟨p₂, _, q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂₃, rfl, hbelow₁, u₂, u₃, rfl, hbelow₂, rfl⟩
            rw [List.append_nil]
            have hσ_ne := semNT_below_ne_nil M hbelow₁
            rcases σ with _ | ⟨hd_s, tl_s⟩
            · exact False.elim (hσ_ne rfl)
            · intro prev hprev baseLeft x
              have h₁ : M.Reaches₁
                  ⟨p, (optToList a? ++ (u₁ ++ u₂)) ++ x, prev :: baseLeft,
                    toTokens (tok :: hd_s :: tl_s)⟩
                  ⟨next, u₁ ++ (u₂ ++ x), tok.toToken :: prev :: baseLeft,
                    toTokens (hd_s :: tl_s)⟩ := by
                rw [reaches₁_iff_exists_action]
                exact ⟨tok, hd_s.toToken :: toTokens tl_s, a?, u₁ ++ (u₂ ++ x),
                  .readMove next .down, rfl, by simp [List.append_assoc], htr, rfl⟩
              have h₂ := hbelow₁ tok.toToken tok.toToken_ne_topMarker (prev :: baseLeft) (u₂ ++ x)
              have h₃ := hbelow₂ prev hprev baseLeft x
              exact ((Reaches.single h₁).trans h₂).trans h₃
    | createStack p₁ γ =>
        cases tok with
        | botMarker => simp [belowRulesForAction] at hrule
        | sym Z =>
            simp only [belowRulesForAction, List.mem_flatMap, List.mem_map] at hrule
            rcases hrule with ⟨p₂, _, q, _, rfl⟩
            obtain ⟨u_rest, rfl, hrest⟩ := semForm_optToRhs_append M a? _ σ hform
            simp only [expandRhs, List.map, SemForm, SemSym] at hrest
            rcases hrest with ⟨u₁, u₂₃, rfl, hframe, u₂, u₃, rfl, hbelow₂, rfl⟩
            rw [List.append_nil]
            intro prev hprev baseLeft x
            have h₁ : M.Reaches₁
                ⟨p, (optToList a? ++ (u₁ ++ u₂)) ++ x, prev :: baseLeft,
                  toTokens (.sym Z :: σ)⟩
                ⟨p₁, u₁ ++ (u₂ ++ x), .topMarker :: .sym Z :: prev :: baseLeft,
                  γ.map .sym ++ .botMarker :: toTokens σ⟩ := by
              rw [reaches₁_iff_exists_action]
              exact ⟨.sym Z, toTokens σ, a?, u₁ ++ (u₂ ++ x), .createStack p₁ γ,
                rfl, by simp [List.append_assoc], htr, rfl⟩
            have h₂ := hframe (.sym Z :: prev :: baseLeft) (u₂ ++ x)
            simp only [afterDestroy] at h₂
            have h₃ := hbelow₂ prev hprev baseLeft x
            exact ((Reaches.single h₁).trans h₂).trans h₃

private theorem transforms_semForm_backward (M : NSA Q T S)
    {w₁ w₂ : List (nsaToGrammar M).ISym} {u : List T}
    (ht : (nsaToGrammar M).Transforms w₁ w₂) (hform₂ : SemForm M w₂ u) :
    SemForm M w₁ u := by
  obtain ⟨r, pre, suf, σ, hr, hlhs, hrhs⟩ := ht
  subst hrhs
  obtain ⟨u_pre_mid, u_suf, rfl, hpre_mid, hsuf⟩ := (semForm_append M).mp hform₂
  obtain ⟨u_pre, u_mid, rfl, hpre, hmid⟩ := (semForm_append M).mp hpre_mid
  have hlhs_sem := rule_sound M hr hmid
  cases hc : r.consume with
  | none =>
      rw [hc] at hlhs hlhs_sem
      subst hlhs
      refine (semForm_append M).mpr ⟨u_pre ++ u_mid, u_suf, rfl, ?_, hsuf⟩
      exact (semForm_append M).mpr ⟨u_pre, u_mid, rfl, hpre, ⟨u_mid, [], by simp, hlhs_sem, rfl⟩⟩
  | some f =>
      rw [hc] at hlhs hlhs_sem
      subst hlhs
      refine (semForm_append M).mpr ⟨u_pre ++ u_mid, u_suf, rfl, ?_, hsuf⟩
      exact (semForm_append M).mpr ⟨u_pre, u_mid, rfl, hpre, ⟨u_mid, [], by simp, hlhs_sem, rfl⟩⟩

public theorem generates_imp_accepts (M : NSA Q T S) {w : List T}
    (hgen : (nsaToGrammar M).Generates w) : w ∈ M.acceptsByEmptyStack := by
  have hback : ∀ {sf₁ sf₂ : List (nsaToGrammar M).ISym},
      (nsaToGrammar M).Derives sf₁ sf₂ → SemForm M sf₂ w → SemForm M sf₁ w := by
    intro sf₁ sf₂ hder
    induction hder with
    | refl => exact id
    | tail _ hstep ih =>
        intro h₂
        exact ih (transforms_semForm_backward M hstep h₂)
  have hinit := hback hgen (semForm_map_terminal M w)
  simp only [SemForm, SemSym] at hinit
  rcases hinit with ⟨u₁, u₂, hw_eq, hstart, rfl⟩
  rw [List.append_nil] at hw_eq
  subst u₁
  exact hstart rfl

/-! ### Completeness (`w ∈ M.acceptsByEmptyStack → (nsaToGrammar M).Generates w`) -/

private def applyPush {F : Type} : Option F → List F → List F
  | none, σ => σ
  | some f, σ => f :: σ

private def applyConsume {F : Type} : Option F → List F → List F
  | none, σ => σ
  | some f, σ => f :: σ

private theorem expandRhs_single (M : NSA Q T S) (B : NT Q S)
    (pushB : Option (StackScanSym S)) (σ : List (StackScanSym S)) :
    (nsaToGrammar M).expandRhs [.nonterminal B pushB] σ =
      [ISym.indexed B (applyPush pushB σ)] := by
  cases pushB <;> rfl

private theorem expandRhs_pair (M : NSA Q T S) (B₁ B₂ : NT Q S)
    (push₁ push₂ : Option (StackScanSym S)) (σ : List (StackScanSym S)) :
    (nsaToGrammar M).expandRhs [.nonterminal B₁ push₁, .nonterminal B₂ push₂] σ =
      [ISym.indexed B₁ (applyPush push₁ σ), ISym.indexed B₂ (applyPush push₂ σ)] := by
  cases push₁ <;> cases push₂ <;> rfl

private theorem derives_opt_zero (M : NSA Q T S) {L : NT Q S}
    {c : Option (StackScanSym S)} {a? : Option T} (σ : List (StackScanSym S))
    (hr : ⟨L, c, optToRhs a?⟩ ∈ (nsaToGrammar M).rules) :
    (nsaToGrammar M).Derives [ISym.indexed L (applyConsume c σ)]
      ((optToList a?).map ISym.terminal) := by
  apply IndexedGrammar.deri_of_tran
  refine ⟨⟨L, c, optToRhs a?⟩, [], [], σ, hr, ?_, ?_⟩
  · cases c <;> rfl
  · cases a? <;> rfl

private theorem derives_opt_one (M : NSA Q T S) {L B : NT Q S}
    {c pushB : Option (StackScanSym S)} {a? : Option T}
    {σ : List (StackScanSym S)} {y₁ : List T}
    (hr : ⟨L, c, optToRhs a? ++ [.nonterminal B pushB]⟩ ∈ (nsaToGrammar M).rules)
    (hB : (nsaToGrammar M).Derives [ISym.indexed B (applyPush pushB σ)]
      (y₁.map ISym.terminal)) :
    (nsaToGrammar M).Derives [ISym.indexed L (applyConsume c σ)]
      ((optToList a? ++ y₁).map ISym.terminal) := by
  have h₀ : (nsaToGrammar M).Transforms
      [ISym.indexed L (applyConsume c σ)]
      ((optToList a?).map ISym.terminal ++ [ISym.indexed B (applyPush pushB σ)]) := by
    refine ⟨_, [], [], σ, hr, ?_, ?_⟩
    · cases c <;> rfl
    · cases a? <;> cases pushB <;> rfl
  have h₁ := IndexedGrammar.deri_with_prefix ((optToList a?).map ISym.terminal) hB
  simpa [List.map_append] using IndexedGrammar.deri_of_tran_deri h₀ h₁

private theorem derives_opt_two (M : NSA Q T S) {L B₁ B₂ : NT Q S}
    {c push₁ push₂ : Option (StackScanSym S)} {a? : Option T}
    {σ : List (StackScanSym S)} {y₁ y₂ : List T}
    (hr : ⟨L, c, optToRhs a? ++ [.nonterminal B₁ push₁, .nonterminal B₂ push₂]⟩ ∈
      (nsaToGrammar M).rules)
    (hB₁ : (nsaToGrammar M).Derives [ISym.indexed B₁ (applyPush push₁ σ)]
      (y₁.map ISym.terminal))
    (hB₂ : (nsaToGrammar M).Derives [ISym.indexed B₂ (applyPush push₂ σ)]
      (y₂.map ISym.terminal)) :
    (nsaToGrammar M).Derives [ISym.indexed L (applyConsume c σ)]
      ((optToList a? ++ (y₁ ++ y₂)).map ISym.terminal) := by
  have h₀ : (nsaToGrammar M).Transforms
      [ISym.indexed L (applyConsume c σ)]
      ((optToList a?).map ISym.terminal ++
        ([ISym.indexed B₁ (applyPush push₁ σ)] ++ [ISym.indexed B₂ (applyPush push₂ σ)])) := by
    refine ⟨_, [], [], σ, hr, ?_, ?_⟩
    · cases c <;> rfl
    · cases a? <;> cases push₁ <;> cases push₂ <;> rfl
  have h₁ := IndexedGrammar.deri_with_suffix [ISym.indexed B₂ (applyPush push₂ σ)] hB₁
  have h₂ := IndexedGrammar.deri_with_prefix (y₁.map ISym.terminal) hB₂
  have h₁₂ := IndexedGrammar.deri_with_prefix ((optToList a?).map ISym.terminal) (h₁.trans h₂)
  simpa [List.map_append, List.append_assoc] using IndexedGrammar.deri_of_tran_deri h₀ h₁₂

/-! #### Rule Membership Lemmas -/

private theorem mem_rules_start (M : NSA Q T S) (q_f : Q) :
    ⟨.start, none, [.nonterminal (.frame [M.start_symbol] M.initial_state q_f) none]⟩ ∈
      (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨q_f, mem_univQ q_f, rfl⟩

private theorem mem_rules_frame (M : NSA Q T S) {γ : List S} (hγ : γ ∈ frameLists M)
    (p q r : Q) :
    ⟨.frame γ p q, none,
      [.nonterminal (.popRev γ.reverse p r) (some .botMarker),
       .nonterminal (.emptyBot r q) none]⟩ ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  unfold frameRules
  rw [List.mem_flatMap]; refine ⟨γ, hγ, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]; refine ⟨q, mem_univQ q, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_univQ r, rfl⟩

private theorem mem_rules_popRev_nil (M : NSA Q T S) (p : Q) :
    ⟨.popRev [] p p, none, []⟩ ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨p, mem_univQ p, rfl⟩

private theorem mem_rules_popRev_cons (M : NSA Q T S) {Z_bot : S} {rest_rev : List S}
    (hmem : Z_bot :: rest_rev ∈ revLists M) (p q r : Q) :
    ⟨.popRev (Z_bot :: rest_rev) p q, none,
      [.nonterminal (.popRev rest_rev p r) (some (.sym Z_bot)),
       .nonterminal (.popTop Z_bot r q) none]⟩ ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_right
  unfold popRevConsRules
  rw [List.mem_flatMap]; refine ⟨Z_bot :: rest_rev, hmem, ?_⟩
  dsimp only
  rw [List.mem_flatMap]; refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]; refine ⟨q, mem_univQ q, ?_⟩
  exact List.mem_map.mpr ⟨r, mem_univQ r, rfl⟩

private theorem mem_rules_emptyBot (M : NSA Q T S) {p : Q} {a? : Option T}
    {act : NSAAction Q S} (htr : act ∈ M.transitions p a? .botMarker)
    {r : GRule Q T S} (hr : r ∈ emptyBotRulesForAction p a? act) :
    r ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  unfold emptyBotRules
  rw [List.mem_flatMap]; refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]; refine ⟨a?, mem_univOptT a?, ?_⟩
  rw [List.mem_flatMap]; exact ⟨act, (mem_actList M).mpr htr, hr⟩

private theorem mem_rules_popTop (M : NSA Q T S) {Z : S} {p : Q} {a? : Option T}
    {act : NSAAction Q S} (htr : act ∈ M.transitions p a? (.sym Z))
    {r : GRule Q T S} (hr : r ∈ popTopRulesForAction Z p a? act) :
    r ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_left; apply List.mem_append_right
  unfold popTopRules
  rw [List.mem_flatMap]; refine ⟨Z, mem_univS Z, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]; refine ⟨a?, mem_univOptT a?, ?_⟩
  rw [List.mem_flatMap]; exact ⟨act, (mem_actList M).mpr htr, hr⟩

private theorem mem_rules_below (M : NSA Q T S) {tok : StackScanSym S} {p : Q} {a? : Option T}
    {act : NSAAction Q S} (htr : act ∈ M.transitions p a? tok)
    {r : GRule Q T S} (hr : r ∈ belowRulesForAction tok p a? act) :
    r ∈ (nsaToGrammar M).rules := by
  unfold nsaToGrammar
  apply List.mem_append_right
  unfold belowRules
  rw [List.mem_flatMap]; refine ⟨tok, mem_univScan tok, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p, mem_univQ p, ?_⟩
  rw [List.mem_flatMap]; refine ⟨a?, mem_univOptT a?, ?_⟩
  rw [List.mem_flatMap]; exact ⟨act, (mem_actList M).mpr htr, hr⟩

/-! #### Continuation Statements & Strong Induction on Step Count `m` -/

private def BelowCont (M : NSA Q T S) (m : ℕ) : Prop :=
  ∀ {p q_f : Q} {x : List T} {prev : StackToken S} {baseLeft : List (StackToken S)}
    {σ : List (StackScanSym S)},
    prev ≠ .topMarker →
    M.ReachesIn m ⟨p, x, prev :: baseLeft, toTokens σ⟩ ⟨q_f, [], [], []⟩ →
    ∃ (q : Q) (m₂ : ℕ) (y₁ y₂ : List T),
      x = y₁ ++ y₂ ∧ m₂ < m ∧
      (nsaToGrammar M).Derives [ISym.indexed (.below p q) σ] (y₁.map ISym.terminal) ∧
      M.ReachesIn m₂ ⟨q, y₂, baseLeft, prev :: toTokens σ⟩ ⟨q_f, [], [], []⟩

private def PopTopCont (M : NSA Q T S) (m : ℕ) : Prop :=
  ∀ {Z : S} {p q_f : Q} {x : List T} {baseLeft : List (StackToken S)}
    {σ : List (StackScanSym S)},
    M.ReachesIn m ⟨p, x, .topMarker :: baseLeft, .sym Z :: toTokens σ⟩ ⟨q_f, [], [], []⟩ →
    ∃ (q : Q) (m₂ : ℕ) (y₁ y₂ : List T),
      x = y₁ ++ y₂ ∧ m₂ < m ∧
      (nsaToGrammar M).Derives [ISym.indexed (.popTop Z p q) σ] (y₁.map ISym.terminal) ∧
      M.ReachesIn m₂ ⟨q, y₂, .topMarker :: baseLeft, toTokens σ⟩ ⟨q_f, [], [], []⟩

private def EmptyBotCont (M : NSA Q T S) (m : ℕ) : Prop :=
  ∀ {p q_f : Q} {x : List T} {baseLeft : List (StackToken S)}
    {σ : List (StackScanSym S)},
    M.ReachesIn m ⟨p, x, .topMarker :: baseLeft, .botMarker :: toTokens σ⟩ ⟨q_f, [], [], []⟩ →
    ∃ (q : Q) (m₂ : ℕ) (y₁ y₂ : List T),
      x = y₁ ++ y₂ ∧ m₂ < m ∧
      (nsaToGrammar M).Derives [ISym.indexed (.emptyBot p q) σ] (y₁.map ISym.terminal) ∧
      M.ReachesIn m₂ (afterDestroy q y₂ baseLeft (toTokens σ)) ⟨q_f, [], [], []⟩

/-- Chain `PopTopCont` along a reversed symbol list `γ_rev ∈ revLists M` using step budget `≤ n`. -/
private theorem popRev_continuation (M : NSA Q T S) {n : ℕ}
    (hPop : ∀ k ≤ n, PopTopCont M k)
    {γ_rev : List S} (hγ : γ_rev ∈ revLists M)
    {k : ℕ} (hk : k ≤ n)
    {p q_f : Q} {x : List T} {baseLeft : List (StackToken S)} {σ : List (StackScanSym S)}
    (hrun : M.ReachesIn k
      ⟨p, x, .topMarker :: baseLeft, γ_rev.reverse.map .sym ++ toTokens σ⟩
      ⟨q_f, [], [], []⟩) :
    ∃ (q : Q) (k₂ : ℕ) (y₁ y₂ : List T),
      x = y₁ ++ y₂ ∧ k₂ ≤ k ∧
      (nsaToGrammar M).Derives [ISym.indexed (.popRev γ_rev p q) σ] (y₁.map ISym.terminal) ∧
      M.ReachesIn k₂ ⟨q, y₂, .topMarker :: baseLeft, toTokens σ⟩ ⟨q_f, [], [], []⟩ := by
  induction γ_rev generalizing k p x σ with
  | nil =>
      refine ⟨p, k, [], x, rfl, le_rfl, ?_, hrun⟩
      exact derives_opt_zero M (a? := none) σ (mem_rules_popRev_nil M p)
  | cons Z_bot rest_rev ih =>
      have hrest_mem : rest_rev ∈ revLists M := tail_mem_revLists M hγ
      have hrun' : M.ReachesIn k
          ⟨p, x, .topMarker :: baseLeft,
            rest_rev.reverse.map .sym ++ toTokens (.sym Z_bot :: σ)⟩
          ⟨q_f, [], [], []⟩ := by
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrun
      obtain ⟨r, k₁, y_rest, x_mid, rfl, hk₁, hder_rest, hrun_mid⟩ :=
        ih hrest_mem hk hrun'
      obtain ⟨q, k₂, y_bot, y₂, rfl, hk₂, hder_bot, hrun_end⟩ :=
        hPop k₁ (le_trans hk₁ hk) hrun_mid
      refine ⟨q, k₂, y_rest ++ y_bot, y₂, by simp [List.append_assoc],
        le_trans (Nat.le_of_lt hk₂) hk₁, ?_, hrun_end⟩
      exact derives_opt_two M (a? := none) (c := none)
        (push₁ := some (.sym Z_bot)) (push₂ := none)
        (mem_rules_popRev_cons M hγ p q r) hder_rest hder_bot

/-- Chain `popRev_continuation` and `EmptyBotCont` for `γ ∈ frameLists M` at step budget `≤ n`. -/
private theorem frame_continuation (M : NSA Q T S) {n : ℕ}
    (hPop : ∀ k ≤ n, PopTopCont M k)
    (hBot : ∀ k ≤ n, EmptyBotCont M k)
    {γ : List S} (hγ : γ ∈ frameLists M)
    {k : ℕ} (hk : k ≤ n)
    {p q_f : Q} {x : List T} {baseLeft : List (StackToken S)} {σ : List (StackScanSym S)}
    (hrun : M.ReachesIn k
      ⟨p, x, .topMarker :: baseLeft, γ.map .sym ++ .botMarker :: toTokens σ⟩
      ⟨q_f, [], [], []⟩) :
    ∃ (q : Q) (k₂ : ℕ) (y₁ y₂ : List T),
      x = y₁ ++ y₂ ∧ k₂ < k ∧
      (nsaToGrammar M).Derives [ISym.indexed (.frame γ p q) σ] (y₁.map ISym.terminal) ∧
      M.ReachesIn k₂ (afterDestroy q y₂ baseLeft (toTokens σ)) ⟨q_f, [], [], []⟩ := by
  have hrev_mem : γ.reverse ∈ revLists M := reverse_mem_revLists_of_frame M hγ
  have hrun' : M.ReachesIn k
      ⟨p, x, .topMarker :: baseLeft,
        (γ.reverse).reverse.map .sym ++ toTokens (.botMarker :: σ)⟩
      ⟨q_f, [], [], []⟩ := by
    simpa [List.reverse_reverse] using hrun
  obtain ⟨r, k₁, y_pop, x_mid, rfl, hk₁, hder_pop, hrun_mid⟩ :=
    popRev_continuation M hPop hrev_mem hk hrun'
  obtain ⟨q, k₂, y_bot, y₂, rfl, hk₂, hder_bot, hrun_end⟩ :=
    hBot k₁ (le_trans hk₁ hk) hrun_mid
  refine ⟨q, k₂, y_pop ++ y_bot, y₂, by simp [List.append_assoc],
    Nat.lt_of_lt_of_le hk₂ hk₁, ?_, hrun_end⟩
  exact derives_opt_two M (a? := none) (c := none)
    (push₁ := some .botMarker) (push₂ := none)
    (mem_rules_frame M hγ p q r) hder_pop hder_bot

/-- Simultaneous strong induction proving `BelowCont m ∧ PopTopCont m ∧ EmptyBotCont m`
for all step counts `m : ℕ`. -/
private theorem all_continuations (M : NSA Q T S) (m : ℕ) :
    BelowCont M m ∧ PopTopCont M m ∧ EmptyBotCont M m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero =>
          refine ⟨?_, ?_, ?_⟩
          · intro _ _ _ _ _ _ _ h₀
            have heq := reachesIn_zero h₀; simp at heq
          · intro _ _ _ _ _ _ h₀
            have heq := reachesIn_zero h₀; simp at heq
          · intro _ _ _ _ _ h₀
            have heq := reachesIn_zero h₀; simp at heq
      | succ n =>
          have hBelow_le : ∀ k ≤ n, BelowCont M k := fun k hk => (ih k (Nat.lt_succ_of_le hk)).1
          have hPop_le : ∀ k ≤ n, PopTopCont M k := fun k hk => (ih k (Nat.lt_succ_of_le hk)).2.1
          have hBot_le : ∀ k ≤ n, EmptyBotCont M k := fun k hk => (ih k (Nat.lt_succ_of_le hk)).2.2
          refine ⟨?_, ?_, ?_⟩
          · -- 1. `BelowCont M (n + 1)`
            intro p q_f x prev baseLeft σ hprev hrun
            obtain ⟨c₁, hc₁, hrest⟩ := reachesIn_iff_split_first.mpr hrun
            obtain ⟨tok, rightRest, a?, w', act, hright, rfl, htr, happ⟩ :=
              reaches₁_iff_exists_action.mp (reaches₁_iff_reachesIn_one.mpr hc₁)
            dsimp only at hright htr happ
            rcases σ with _ | ⟨hd_tok, σ_tail⟩
            · simp at hright
            · simp only [toTokens_cons, List.cons.injEq] at hright
              have htok_eq : hd_tok = tok := StackScanSym.toToken_injective hright.1
              subst hd_tok
              have hrr_eq : rightRest = toTokens σ_tail := hright.2.symm
              subst rightRest
              cases act with
              | pushdown _ _ =>
                  cases prev <;> simp [applyAction] at hprev happ
              | destroyStack _ =>
                  cases prev <;> simp [applyAction] at hprev happ
              | readMove next dir =>
                  cases dir with
                  | up =>
                      cases prev with
                      | topMarker => exact False.elim (hprev rfl)
                      | sym Z =>
                          simp [applyAction] at happ
                          subst c₁
                          refine ⟨next, n, optToList a?, w', rfl, Nat.lt_succ_self n, ?_, hrest⟩
                          exact derives_opt_zero M (c := some tok) (a? := a?) σ_tail
                            (mem_rules_below M htr (List.mem_singleton.mpr rfl))
                      | botMarker =>
                          simp [applyAction] at happ
                          subst c₁
                          refine ⟨next, n, optToList a?, w', rfl, Nat.lt_succ_self n, ?_, hrest⟩
                          exact derives_opt_zero M (c := some tok) (a? := a?) σ_tail
                            (mem_rules_below M htr (List.mem_singleton.mpr rfl))
                  | stay =>
                      simp [applyAction] at happ
                      subst c₁
                      obtain ⟨q, m₂, y₁, y₂, rfl, hm₂, hder, hend⟩ :=
                        hBelow_le n le_rfl hprev (σ := tok :: σ_tail) hrest
                      refine ⟨q, m₂, optToList a? ++ y₁, y₂, by simp [List.append_assoc],
                        Nat.lt_trans hm₂ (Nat.lt_succ_self n), ?_, hend⟩
                      exact derives_opt_one M (c := some tok) (pushB := some tok)
                        (mem_rules_below M htr
                          (by simp [belowRulesForAction]; exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩))
                        hder
                  | down =>
                      rcases htail_eq : σ_tail with _ | ⟨next_s, tail'⟩
                      · rw [htail_eq] at happ; simp [applyAction] at happ
                      · rw [htail_eq] at happ
                        simp [applyAction] at happ
                        subst c₁
                        obtain ⟨p₂, k₁, y_down, x_mid, rfl, hk₁, hder₁, hmid⟩ :=
                          hBelow_le n le_rfl tok.toToken_ne_topMarker
                            (σ := next_s :: tail') hrest
                        obtain ⟨q, m₂, y_rem, y₂, rfl, hm₂, hder₂, hend⟩ :=
                          hBelow_le k₁ (Nat.le_of_lt hk₁) hprev
                            (σ := tok :: next_s :: tail') hmid
                        refine ⟨q, m₂, optToList a? ++ (y_down ++ y_rem), y₂,
                          by simp [List.append_assoc],
                          Nat.lt_trans hm₂ (Nat.lt_trans hk₁ (Nat.lt_succ_self n)), ?_, hend⟩
                        have hmem_r :
                            ⟨.below p q, some tok,
                              optToRhs a? ++
                                [.nonterminal (.below next p₂) none,
                                 .nonterminal (.below p₂ q) (some tok)]⟩ ∈
                            belowRulesForAction tok p a? (.readMove next .down) := by
                          dsimp only [belowRulesForAction]
                          rw [List.mem_flatMap]; refine ⟨p₂, mem_univQ p₂, ?_⟩
                          exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                        exact derives_opt_two M (c := some tok) (push₁ := none)
                          (push₂ := some tok) (mem_rules_below M htr hmem_r) hder₁ hder₂
              | createStack p₁ γ =>
                  cases tok with
                  | botMarker => simp [applyAction] at happ
                  | sym Z =>
                      simp [applyAction] at happ
                      subst c₁
                      have hγ_mem := create_mem_frameLists M htr
                      obtain ⟨p₂, k₁, y_fr, x_mid, rfl, hk₁, hder₁, hmid⟩ :=
                        frame_continuation M hPop_le hBot_le hγ_mem le_rfl hrest
                      simp only [afterDestroy] at hmid
                      obtain ⟨q, m₂, y_rem, y₂, rfl, hm₂, hder₂, hend⟩ :=
                        hBelow_le k₁ (Nat.le_of_lt hk₁) hprev (σ := .sym Z :: σ_tail) hmid
                      refine ⟨q, m₂, optToList a? ++ (y_fr ++ y_rem), y₂,
                        by simp [List.append_assoc],
                        Nat.lt_trans hm₂ (Nat.lt_trans hk₁ (Nat.lt_succ_self n)), ?_, hend⟩
                      have hmem_r :
                          ⟨.below p q, some (.sym Z),
                            optToRhs a? ++
                              [.nonterminal (.frame γ p₁ p₂) none,
                               .nonterminal (.below p₂ q) (some (.sym Z))]⟩ ∈
                          belowRulesForAction (.sym Z) p a? (.createStack p₁ γ) := by
                        dsimp only [belowRulesForAction]
                        rw [List.mem_flatMap]; refine ⟨p₂, mem_univQ p₂, ?_⟩
                        exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                      exact derives_opt_two M (c := some (.sym Z)) (push₁ := none)
                        (push₂ := some (.sym Z)) (mem_rules_below M htr hmem_r) hder₁ hder₂
          · -- 2. `PopTopCont M (n + 1)`
            intro Z p q_f x baseLeft σ hrun
            obtain ⟨c₁, hc₁, hrest⟩ := reachesIn_iff_split_first.mpr hrun
            obtain ⟨scanSym, rightRest, a?, w', act, hright, rfl, htr, happ⟩ :=
              reaches₁_iff_exists_action.mp (reaches₁_iff_reachesIn_one.mpr hc₁)
            dsimp only at hright htr happ
            have hs : scanSym = .sym Z :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = toTokens σ := (List.cons.inj hright).2.symm
            subst hs rightRest
            cases act with
            | destroyStack _ => simp [applyAction] at happ
            | pushdown p' push =>
                simp [applyAction] at happ
                subst c₁
                have hpush_mem :=
                  reverse_mem_revLists_of_push M (push_mem_pushLists M htr)
                have hrest' : M.ReachesIn n
                    ⟨p', w', .topMarker :: baseLeft,
                      (push.reverse).reverse.map .sym ++ toTokens σ⟩
                    ⟨q_f, [], [], []⟩ := by
                  simpa [List.reverse_reverse] using hrest
                obtain ⟨q, m₂, y_pop, y₂, rfl, hm₂, hder, hend⟩ :=
                  popRev_continuation M hPop_le hpush_mem le_rfl hrest'
                refine ⟨q, m₂, optToList a? ++ y_pop, y₂, by simp [List.append_assoc],
                  Nat.lt_succ_of_le hm₂, ?_, hend⟩
                have hmem_r :
                    ⟨.popTop Z p q, none,
                      optToRhs a? ++ [.nonterminal (.popRev push.reverse p' q) none]⟩ ∈
                    popTopRulesForAction Z p a? (.pushdown p' push) :=
                  List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                exact derives_opt_one M (c := none) (pushB := none)
                  (mem_rules_popTop M htr hmem_r) hder
            | readMove next dir =>
                cases dir with
                | up => simp [applyAction] at happ
                | stay =>
                    simp [applyAction] at happ
                    subst c₁
                    obtain ⟨q, m₂, y₁, y₂, rfl, hm₂, hder, hend⟩ :=
                      hPop_le n le_rfl hrest
                    refine ⟨q, m₂, optToList a? ++ y₁, y₂, by simp [List.append_assoc],
                      Nat.lt_trans hm₂ (Nat.lt_succ_self n), ?_, hend⟩
                    have hmem_r :
                        ⟨.popTop Z p q, none,
                          optToRhs a? ++ [.nonterminal (.popTop Z next q) none]⟩ ∈
                        popTopRulesForAction Z p a? (.readMove next .stay) :=
                      List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                    exact derives_opt_one M (c := none) (pushB := none)
                      (mem_rules_popTop M htr hmem_r) hder
                | down =>
                    rcases hσ_eq : σ with _ | ⟨hd_s, tl_s⟩
                    · rw [hσ_eq] at happ; simp [applyAction] at happ
                    · rw [hσ_eq] at happ
                      simp [applyAction] at happ
                      subst c₁
                      obtain ⟨p₂, k₁, y_down, x_mid, rfl, hk₁, hder₁, hmid⟩ :=
                        hBelow_le n le_rfl (by simp) (σ := hd_s :: tl_s) hrest
                      obtain ⟨q, m₂, y_rem, y₂, rfl, hm₂, hder₂, hend⟩ :=
                        hPop_le k₁ (Nat.le_of_lt hk₁) hmid
                      refine ⟨q, m₂, optToList a? ++ (y_down ++ y_rem), y₂,
                        by simp [List.append_assoc],
                        Nat.lt_trans hm₂ (Nat.lt_trans hk₁ (Nat.lt_succ_self n)), ?_, hend⟩
                      have hmem_r :
                          ⟨.popTop Z p q, none,
                            optToRhs a? ++
                              [.nonterminal (.below next p₂) none,
                               .nonterminal (.popTop Z p₂ q) none]⟩ ∈
                          popTopRulesForAction Z p a? (.readMove next .down) := by
                        dsimp only [popTopRulesForAction]
                        rw [List.mem_flatMap]; refine ⟨p₂, mem_univQ p₂, ?_⟩
                        exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                      exact derives_opt_two M (c := none) (push₁ := none) (push₂ := none)
                        (mem_rules_popTop M htr hmem_r) hder₁ hder₂
            | createStack p₁ γ =>
                simp [applyAction] at happ
                subst c₁
                have hγ_mem := create_mem_frameLists M htr
                obtain ⟨p₂, k₁, y_fr, x_mid, rfl, hk₁, hder₁, hmid⟩ :=
                  frame_continuation M hPop_le hBot_le hγ_mem le_rfl hrest
                simp only [afterDestroy] at hmid
                obtain ⟨q, m₂, y_rem, y₂, rfl, hm₂, hder₂, hend⟩ :=
                  hPop_le k₁ (Nat.le_of_lt hk₁) hmid
                refine ⟨q, m₂, optToList a? ++ (y_fr ++ y_rem), y₂,
                  by simp [List.append_assoc],
                  Nat.lt_trans hm₂ (Nat.lt_trans hk₁ (Nat.lt_succ_self n)), ?_, hend⟩
                have hmem_r :
                    ⟨.popTop Z p q, none,
                      optToRhs a? ++
                        [.nonterminal (.frame γ p₁ p₂) none,
                         .nonterminal (.popTop Z p₂ q) none]⟩ ∈
                    popTopRulesForAction Z p a? (.createStack p₁ γ) := by
                  dsimp only [popTopRulesForAction]
                  rw [List.mem_flatMap]; refine ⟨p₂, mem_univQ p₂, ?_⟩
                  exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                exact derives_opt_two M (c := none) (push₁ := none) (push₂ := none)
                  (mem_rules_popTop M htr hmem_r) hder₁ hder₂
          · -- 3. `EmptyBotCont M (n + 1)`
            intro p q_f x baseLeft σ hrun
            obtain ⟨c₁, hc₁, hrest⟩ := reachesIn_iff_split_first.mpr hrun
            obtain ⟨scanSym, rightRest, a?, w', act, hright, rfl, htr, happ⟩ :=
              reaches₁_iff_exists_action.mp (reaches₁_iff_reachesIn_one.mpr hc₁)
            dsimp only at hright htr happ
            have hs : scanSym = .botMarker :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = toTokens σ := (List.cons.inj hright).2.symm
            subst hs rightRest
            cases act with
            | pushdown _ _ => simp [applyAction] at happ
            | createStack _ _ => simp [applyAction] at happ
            | destroyStack next =>
                simp [applyAction] at happ
                subst c₁
                refine ⟨next, n, optToList a?, w', rfl, Nat.lt_succ_self n, ?_, hrest⟩
                exact derives_opt_zero M (c := none) (a? := a?) σ
                  (mem_rules_emptyBot M htr (List.mem_singleton.mpr rfl))
            | readMove next dir =>
                cases dir with
                | up => simp [applyAction] at happ
                | stay =>
                    simp [applyAction] at happ
                    subst c₁
                    obtain ⟨q, m₂, y₁, y₂, rfl, hm₂, hder, hend⟩ :=
                      hBot_le n le_rfl hrest
                    refine ⟨q, m₂, optToList a? ++ y₁, y₂, by simp [List.append_assoc],
                      Nat.lt_trans hm₂ (Nat.lt_succ_self n), ?_, hend⟩
                    have hmem_r :
                        ⟨.emptyBot p q, none,
                          optToRhs a? ++ [.nonterminal (.emptyBot next q) none]⟩ ∈
                        emptyBotRulesForAction (S := S) p a? (.readMove next .stay) :=
                      List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                    exact derives_opt_one M (c := none) (pushB := none)
                      (mem_rules_emptyBot M htr hmem_r) hder
                | down =>
                    rcases hσ_eq : σ with _ | ⟨hd_s, tl_s⟩
                    · rw [hσ_eq] at happ; simp [applyAction] at happ
                    · rw [hσ_eq] at happ
                      simp [applyAction] at happ
                      subst c₁
                      obtain ⟨p₂, k₁, y_down, x_mid, rfl, hk₁, hder₁, hmid⟩ :=
                        hBelow_le n le_rfl (by simp) (σ := hd_s :: tl_s) hrest
                      obtain ⟨q, m₂, y_rem, y₂, rfl, hm₂, hder₂, hend⟩ :=
                        hBot_le k₁ (Nat.le_of_lt hk₁) hmid
                      refine ⟨q, m₂, optToList a? ++ (y_down ++ y_rem), y₂,
                        by simp [List.append_assoc],
                        Nat.lt_trans hm₂ (Nat.lt_trans hk₁ (Nat.lt_succ_self n)), ?_, hend⟩
                      have hmem_r :
                          ⟨.emptyBot p q, none,
                            optToRhs a? ++
                              [.nonterminal (.below next p₂) none,
                               .nonterminal (.emptyBot p₂ q) none]⟩ ∈
                          emptyBotRulesForAction (S := S) p a? (.readMove next .down) := by
                        dsimp only [emptyBotRulesForAction]
                        rw [List.mem_flatMap]; refine ⟨p₂, mem_univQ p₂, ?_⟩
                        exact List.mem_map.mpr ⟨q, mem_univQ q, rfl⟩
                      exact derives_opt_two M (c := none) (push₁ := none) (push₂ := none)
                        (mem_rules_emptyBot M htr hmem_r) hder₁ hder₂

public theorem accepts_imp_generates (M : NSA Q T S) {w : List T}
    (hacc : w ∈ M.acceptsByEmptyStack) : (nsaToGrammar M).Generates w := by
  rcases hacc with ⟨q_f, hreach⟩
  obtain ⟨n, hn⟩ := reaches_iff_reachesIn.mp hreach
  have hPop_le : ∀ k ≤ n, PopTopCont M k := fun k _ => (all_continuations M k).2.1
  have hBot_le : ∀ k ≤ n, EmptyBotCont M k := fun k _ => (all_continuations M k).2.2
  have hinit_run : M.ReachesIn n
      ⟨M.initial_state, w, .topMarker :: [],
        [M.start_symbol].map .sym ++ .botMarker :: toTokens []⟩
      ⟨q_f, [], [], []⟩ := hn
  obtain ⟨q_end, k₂, y₁, y₂, hw_eq, _, hder_frame, hend⟩ :=
    frame_continuation M hPop_le hBot_le (start_mem_frameLists M) le_rfl hinit_run
  simp only [afterDestroy, toTokens_nil] at hend
  have hend_eq := reaches_empty_right (reaches_of_reachesIn hend)
  have hy₂ : y₂ = [] := (conf.mk.inj hend_eq).2.1.symm
  subst hy₂
  rw [List.append_nil] at hw_eq
  subst y₁
  unfold IndexedGrammar.Generates
  simpa [nsaToGrammar, applyConsume, optToList] using
    derives_opt_one M (L := .start) (c := none) (a? := none) (pushB := none) (σ := [])
      (mem_rules_start M q_end) hder_frame

/-- The generated language of `nsaToGrammar M` equals `M.acceptsByEmptyStack`. -/
public theorem nsaToGrammar_language (M : NSA Q T S) :
    (nsaToGrammar M).Language = M.acceptsByEmptyStack := by
  ext w
  exact ⟨generates_imp_accepts M, accepts_imp_generates M⟩

end Construction

end

end NSAToIndexed

/-! ### Top-Level Theorem: `is_NSA L → is_Indexed L` -/

section TopLevel

open NSA NSAToIndexed

variable {T : Type} [Fintype T]

/-- Every language recognized by a one-way nested stack automaton via empty-stack acceptance
is an indexed language. -/
public theorem is_Indexed_of_is_NSA {L : Language T} (hL : is_NSA L) :
    is_Indexed L := by
  rcases hL with ⟨Q, S, _, _, M, rfl⟩
  exact ⟨nsaToGrammar M, nsaToGrammar_language M⟩

end TopLevel
