module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.NestedStack.Definition
public import Langlib.Classes.Indexed.Definition
import Langlib.Grammars.Indexed.NormalForm.NormalForm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
@[expose]
public section

/-! # Indexed Grammar to Nested Stack Automaton

This file proves the grammar-to-automaton direction of Aho's Equivalence Theorem (1969):
every indexed language over a finite terminal alphabet is recognized by a one-way nested
stack automaton (`is_Indexed L → is_NSA L`).

## Construction Overview

For an inhabited terminal alphabet `T`, any indexed grammar has a finite-support normal-form
grammar `g` (`IsNormalForm`) generating `L \ {[]}` (`exists_finiteSupport_normalForm_nonempty`).
Every rule of `g` has one of the four Aho normal forms:
1. `A → B C` (binary split)
2. `A f → B` (flag consumption)
3. `A → B f` (flag push)
4. `A → a` (terminal emission)

We construct an NSA `nfToNSA g acceptEmpty` with stack alphabet `g.nt ⊕ Option g.flag`
(`.inl A` for waiting nonterminals, `.inr (some f)` for flags, `.inr none` for the outer
bottom sentinel `⊥`) and control states `.init`, `.exec`, `.spawn B`, `.seek A`, `.ret`,
`.finish`:
- **Completeness (`Grammar → NSA`)** is proved compositionally via `SimNT` and
  `RightRepresents`, avoiding parse-tree or leftmost-derivation machinery.
- **Soundness (`NSA → Grammar`)** is proved via an explicit spine context invariant
  `ExecInv` that maps every reachable configuration of `nfToNSA` to its exact pending
  sentential form in `g`.
-/

namespace IndexedToNSA

open NSA IndexedGrammar

/-! ### Empty and Epsilon Helper NSAs (for `IsEmpty T` edge cases) -/

section EmptyAlphabetHelpers

variable {T : Type} [Fintype T]

private def emptyLangNSA (T : Type) [Fintype T] : NSA PUnit T PUnit where
  initial_state := PUnit.unit
  start_symbol := PUnit.unit
  final_states := ∅
  transitions _ _ _ := ∅
  finite _ _ _ := Set.finite_empty

private theorem emptyLangNSA_accepts :
    (emptyLangNSA T).acceptsByEmptyStack = (0 : Language T) := by
  ext w
  constructor
  · rintro ⟨q, hreach⟩
    obtain ⟨n, hn⟩ := reaches_iff_reachesIn.mp hreach
    cases n with
    | zero =>
        have heq := reachesIn_zero hn
        simp [initConf] at heq
    | succ n =>
        obtain ⟨c₁, hc₁, _⟩ := reachesIn_iff_split_first.mpr hn
        obtain ⟨_, _, _, _, _, _, _, htr, _⟩ :=
          reaches₁_iff_exists_action.mp (reaches₁_iff_reachesIn_one.mpr hc₁)
        exact False.elim htr
  · intro h
    cases h

private def epsLangNSA (T : Type) [Fintype T] : NSA Bool T PUnit where
  initial_state := false
  start_symbol := PUnit.unit
  final_states := ∅
  transitions q a? s :=
    match q, a?, s with
    | false, none, .sym _ => { .pushdown true [] }
    | true, none, .botMarker => { .destroyStack true }
    | _, _, _ => ∅
  finite q a? s := by
    cases q <;> cases a? <;> cases s <;> simp

private theorem epsLangNSA_accepts :
    (epsLangNSA T).acceptsByEmptyStack = (1 : Language T) := by
  ext w
  constructor
  · rintro ⟨q, hreach⟩
    have hinv : ∀ {c : (epsLangNSA T).conf},
        (epsLangNSA T).Reaches ((epsLangNSA T).initConf w) c → c.input = w := by
      intro c hc
      induction hc with
      | refl => rfl
      | @tail c₁ c₂ _ hstep ih =>
          obtain ⟨s, _, a?, w', act, _, hinp, htr, happ⟩ := reaches₁_iff_exists_action.mp hstep
          have hw₂ := applyAction_input happ
          cases hq : c₁.state <;> cases a? <;> cases s <;>
            simp [epsLangNSA, hq] at htr
          all_goals
            simp [optToList] at hinp
            exact hw₂.trans (hinp.symm.trans ih)
    exact (hinv hreach).symm
  · intro hw
    change w = [] at hw
    subst hw
    refine ⟨true, ?_⟩
    have h₁ : (epsLangNSA T).Reaches₁ ((epsLangNSA T).initConf [])
        ⟨true, [], [.topMarker], [.botMarker]⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym PUnit.unit, [.botMarker], none, [], .pushdown true [], rfl, rfl, ?_, rfl⟩
      simp [initConf, epsLangNSA]
    have h₂ : (epsLangNSA T).Reaches₁ ⟨true, [], [.topMarker], [.botMarker]⟩
        ⟨true, [], [], []⟩ := by
      rw [reaches₁_iff_exists_action]
      exact ⟨.botMarker, [], none, [], .destroyStack true, rfl, rfl, by simp [epsLangNSA], rfl⟩
    exact (Reaches.single h₁).tail h₂

end EmptyAlphabetHelpers

/-! ### Normal-Form Indexed Grammar to NSA Construction -/

section NormalFormSimulation

variable {T : Type} [Fintype T]

/-- Stack alphabet for simulating an indexed grammar `g`:
- `Sum.inl A`: waiting nonterminal `A : g.nt`
- `Sum.inr (some f)`: index flag `f : g.flag`
- `Sum.inr none`: outer bottom sentinel `⊥` -/
public abbrev NFSym (g : IndexedGrammar T) : Type :=
  g.nt ⊕ Option g.flag

/-- Control states of `nfToNSA`. -/
public inductive NFState (N : Type) where
  | init : NFState N
  | exec : NFState N
  | spawn : N → NFState N
  | seek : N → NFState N
  | ret : NFState N
  | finish : NFState N
deriving DecidableEq

public instance {N : Type} [Fintype N] : Fintype (NFState N) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ N ⊕ N ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .init
        | .inr (.inl ()) => .exec
        | .inr (.inr (.inl B)) => .spawn B
        | .inr (.inr (.inr (.inl A))) => .seek A
        | .inr (.inr (.inr (.inr (.inl ())))) => .ret
        | .inr (.inr (.inr (.inr (.inr ())))) => .finish
      invFun := fun
        | .init => .inl ()
        | .exec => .inr (.inl ())
        | .spawn B => .inr (.inr (.inl B))
        | .seek A => .inr (.inr (.inr (.inl A)))
        | .ret => .inr (.inr (.inr (.inr (.inl ()))))
        | .finish => .inr (.inr (.inr (.inr (.inr ()))))
      left_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | B | A | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Rule predicates for the four Aho normal-form production shapes. -/
public def hasTermRule (g : IndexedGrammar T) (A : g.nt) (a : T) : Prop :=
  ∃ r ∈ g.rules, r.lhs = A ∧ r.consume = none ∧ r.rhs = [IRhsSymbol.terminal a]

public def hasBinRule (g : IndexedGrammar T) (A B C : g.nt) : Prop :=
  ∃ r ∈ g.rules, r.lhs = A ∧ r.consume = none ∧
    r.rhs = [IRhsSymbol.nonterminal B none, IRhsSymbol.nonterminal C none]

public def hasPushRule (g : IndexedGrammar T) (A B : g.nt) (f : g.flag) : Prop :=
  ∃ r ∈ g.rules, r.lhs = A ∧ r.consume = none ∧
    r.rhs = [IRhsSymbol.nonterminal B (some f)]

public def hasPopRule (g : IndexedGrammar T) (A B : g.nt) (f : g.flag) : Prop :=
  ∃ r ∈ g.rules, r.lhs = A ∧ r.consume = some f ∧
    r.rhs = [IRhsSymbol.nonterminal B none]

/-- Transition relation of `nfToNSA g acceptEmpty`. -/
public def nfTransitions (g : IndexedGrammar T) (acceptEmpty : Bool)
    (st : NFState g.nt) (a? : Option T) (s : StackScanSym (NFSym g)) :
    Set (NSAAction (NFState g.nt) (NFSym g)) :=
  match st with
  | .init =>
      match a?, s with
      | none, .sym (.inr none) =>
          { .pushdown .exec [.inl g.initial, .inr none] } ∪
            (if acceptEmpty then { .pushdown .finish [] } else ∅)
      | _, _ => ∅
  | .exec =>
      match a?, s with
      | some a, .sym (.inl A) =>
          { act | hasTermRule g A a ∧ act = .pushdown .ret [] }
      | none, .sym (.inl A) =>
          { act | ∃ B C : g.nt, hasBinRule g A B C ∧
              act = .pushdown (.spawn B) [.inl C] } ∪
          { act | ∃ (B : g.nt) (f : g.flag), hasPushRule g A B f ∧
              act = .pushdown .exec [.inl B, .inr (some f)] } ∪
          { .pushdown (.seek A) [] }
      | _, _ => ∅
  | .spawn B =>
      match a?, s with
      | none, .sym (.inl _) => { .createStack .exec [.inl B] }
      | _, _ => ∅
  | .seek A =>
      match a?, s with
      | none, .botMarker => { .readMove (.seek A) .down }
      | none, .sym (.inr (some f)) =>
          { act | ∃ B : g.nt, hasPopRule g A B f ∧ act = .createStack .exec [.inl B] }
      | _, _ => ∅
  | .ret =>
      match a?, s with
      | none, .sym (.inl _) => { .readMove .exec .stay }
      | none, .sym (.inr (some _)) => { .pushdown .ret [], .readMove .ret .up }
      | none, .botMarker => { .destroyStack .ret, .readMove .ret .up }
      | none, .sym (.inr none) => { .pushdown .finish [] }
      | some _, _ => ∅
  | .finish =>
      match a?, s with
      | none, .botMarker => { .destroyStack .finish }
      | _, _ => ∅

omit [Fintype T] in
public theorem nfTransitions_finite (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) (st : NFState g.nt) (a? : Option T) (s : StackScanSym (NFSym g)) :
    (nfTransitions g acceptEmpty st a? s).Finite := by
  cases st with
  | init =>
      cases a? <;> cases s with
      | botMarker => simp [nfTransitions]
      | sym x =>
          rcases x with A | (_ | f) <;> cases acceptEmpty <;> simp [nfTransitions]
  | exec =>
      cases a? with
      | some a =>
          cases s with
          | botMarker => simp [nfTransitions]
          | sym x =>
              rcases x with A | o
              · dsimp only [nfTransitions]
                apply Set.Finite.subset (Set.finite_singleton (.pushdown .ret []))
                rintro _ ⟨_, rfl⟩; simp
              · simp [nfTransitions]
      | none =>
          cases s with
          | botMarker => simp [nfTransitions]
          | sym x =>
              rcases x with A | o
              · dsimp only [nfTransitions]
                apply Set.Finite.union
                · apply Set.Finite.union
                  · apply Set.Finite.subset
                      ((Set.finite_univ : (Set.univ : Set (g.nt × g.nt)).Finite).image
                        fun p => NSAAction.pushdown (.spawn p.1) [.inl p.2])
                    rintro _ ⟨B, C, _, rfl⟩
                    exact ⟨(B, C), Set.mem_univ _, rfl⟩
                  · apply Set.Finite.subset
                      ((Set.finite_univ : (Set.univ : Set (g.nt × g.flag)).Finite).image
                        fun p => NSAAction.pushdown .exec [.inl p.1, .inr (some p.2)])
                    rintro _ ⟨B, f, _, rfl⟩
                    exact ⟨(B, f), Set.mem_univ _, rfl⟩
                · exact Set.finite_singleton _
              · simp [nfTransitions]
  | spawn B =>
      cases a? <;> cases s with
      | botMarker => simp [nfTransitions]
      | sym x => rcases x with A | o <;> simp [nfTransitions]
  | seek A =>
      cases a? with
      | some a => simp [nfTransitions]
      | none =>
          cases s with
          | botMarker => simp [nfTransitions]
          | sym x =>
              rcases x with B | (_ | f)
              · simp [nfTransitions]
              · simp [nfTransitions]
              · dsimp only [nfTransitions]
                apply Set.Finite.subset
                  ((Set.finite_univ : (Set.univ : Set g.nt).Finite).image
                    fun B => NSAAction.createStack .exec [.inl B])
                rintro _ ⟨B, _, rfl⟩
                exact ⟨B, Set.mem_univ _, rfl⟩
  | ret =>
      cases a? with
      | some a => simp [nfTransitions]
      | none =>
          cases s with
          | botMarker => simp [nfTransitions]
          | sym x => rcases x with A | (_ | f) <;> simp [nfTransitions]
  | finish =>
      cases a? <;> cases s <;> simp [nfTransitions]

/-- The NSA simulating a normal-form indexed grammar `g` (plus `[]` iff `acceptEmpty`). -/
public def nfToNSA (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) : NSA (NFState g.nt) T (NFSym g) where
  initial_state := .init
  start_symbol := .inr none
  final_states := ∅
  transitions := nfTransitions g acceptEmpty
  finite := nfTransitions_finite g acceptEmpty

/-! ### Flag-Suffix Relation `RightRepresents` -/

/-- `RightRepresents r σ` states that `r` consists solely of `.botMarker`s and
`.sym (.inr (some f))` tokens encoding `σ : List g.flag`, terminated by
`[.sym (.inr none), .botMarker]`. -/
private inductive RightRepresents {g : IndexedGrammar T} :
    List (StackToken (NFSym g)) → List g.flag → Prop where
  | sentinel : RightRepresents [.sym (.inr none), .botMarker] []
  | cons_bot {r : List (StackToken (NFSym g))} {σ : List g.flag} :
      RightRepresents r σ → RightRepresents (.botMarker :: r) σ
  | cons_flag (f : g.flag) {r : List (StackToken (NFSym g))} {σ : List g.flag} :
      RightRepresents r σ → RightRepresents (.sym (.inr (some f)) :: r) (f :: σ)

omit [Fintype T] in
private theorem RightRepresents.ne_nil {g : IndexedGrammar T}
    {r : List (StackToken (NFSym g))} {σ : List g.flag}
    (h : RightRepresents r σ) : r ≠ [] := by
  cases h <;> simp

omit [Fintype T] in
private theorem RightRepresents.bot_iff {g : IndexedGrammar T}
    {r : List (StackToken (NFSym g))} {σ : List g.flag} :
    RightRepresents (.botMarker :: r) σ ↔ RightRepresents r σ := by
  constructor
  · intro h; cases h with | cons_bot h' => exact h'
  · exact RightRepresents.cons_bot

omit [Fintype T] in
private theorem RightRepresents.drop_replicate_bot {g : IndexedGrammar T}
    (k : ℕ) {r : List (StackToken (NFSym g))} {σ : List g.flag}
    (h : RightRepresents (List.replicate k .botMarker ++ r) σ) :
    RightRepresents r σ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append] at h
      exact ih (RightRepresents.bot_iff.mp h)

omit [Fintype T] in
private theorem RightRepresents.decompose_cons_flag {g : IndexedGrammar T}
    {r : List (StackToken (NFSym g))} {f : g.flag} {σ : List g.flag}
    (h : RightRepresents r (f :: σ)) :
    ∃ (k : ℕ) (afterF : List (StackToken (NFSym g))),
      r = List.replicate k .botMarker ++ .sym (.inr (some f)) :: afterF ∧
      RightRepresents afterF σ := by
  generalize hσ : f :: σ = full at h
  induction h with
  | sentinel => cases hσ
  | cons_bot _ ih =>
      obtain ⟨k, afterF, hr, hafter⟩ := ih hσ
      exact ⟨k + 1, afterF, by simp [List.replicate_succ, hr], hafter⟩
  | cons_flag f' hsub _ =>
      cases hσ
      exact ⟨0, _, rfl, hsub⟩

/-! ### Completeness: `g.Generates w → w ∈ (nfToNSA g acceptEmpty).acceptsByEmptyStack` -/

private theorem seek_down_replicate (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) (A : g.nt) (w : List T)
    (k : ℕ) (baseLeft remRight : List (StackToken (NFSym g))) (hrem : remRight ≠ []) :
    (nfToNSA g acceptEmpty).Reaches
      ⟨.seek A, w, baseLeft, List.replicate k .botMarker ++ remRight⟩
      ⟨.seek A, w, List.replicate k .botMarker ++ baseLeft, remRight⟩ := by
  induction k generalizing baseLeft with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      exact Reaches.refl _
  | succ k ih =>
      have htail_ne : List.replicate k StackToken.botMarker ++ remRight ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hrem
      rcases htail_eq : List.replicate k (StackToken.botMarker : StackToken (NFSym g)) ++ remRight
        with _ | ⟨hd, tl⟩
      · exact False.elim (htail_ne htail_eq)
      · have hstep : (nfToNSA g acceptEmpty).Reaches₁
            ⟨.seek A, w, baseLeft,
              .botMarker :: (List.replicate k .botMarker ++ remRight)⟩
            ⟨.seek A, w, .botMarker :: baseLeft,
              List.replicate k .botMarker ++ remRight⟩ := by
          rw [reaches₁_iff_exists_action]
          refine ⟨.botMarker, hd :: tl, none, w, .readMove (.seek A) .down,
            by simp [htail_eq], rfl, ?_, ?_⟩
          · simp [nfToNSA, nfTransitions]
          · simp [applyAction, htail_eq]
        have hrec := ih (.botMarker :: baseLeft)
        have hrep : List.replicate k StackToken.botMarker ++
            (StackToken.botMarker :: baseLeft) =
            List.replicate (k + 1) StackToken.botMarker ++ baseLeft := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrec
        simpa only [List.replicate_succ, List.cons_append] using (Reaches.single hstep).trans hrec

private theorem ret_up_replicate (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) (w : List T)
    (k : ℕ) (baseLeft : List (StackToken (NFSym g)))
    (f : g.flag) (afterF : List (StackToken (NFSym g))) :
    (nfToNSA g acceptEmpty).Reaches
      ⟨.ret, w, List.replicate k .botMarker ++ baseLeft, .sym (.inr (some f)) :: afterF⟩
      ⟨.ret, w, baseLeft,
        List.replicate k .botMarker ++ .sym (.inr (some f)) :: afterF⟩ := by
  -- Prove more generally for any `rem` whose head is `.botMarker` or `.sym (.inr (some _))`!
  have hgen : ∀ (m : ℕ) (rem : List (StackToken (NFSym g))),
      (∃ s : StackScanSym (NFSym g),
        (s = .botMarker ∨ ∃ f' : g.flag, s = .sym (.inr (some f'))) ∧
        ∃ r', rem = s.toToken :: r') →
      (nfToNSA g acceptEmpty).Reaches
        ⟨.ret, w, List.replicate m .botMarker ++ baseLeft, rem⟩
        ⟨.ret, w, baseLeft, List.replicate m .botMarker ++ rem⟩ := by
    intro m
    induction m with
    | zero =>
        intro rem _
        simp only [List.replicate_zero, List.nil_append]
        exact Reaches.refl _
    | succ m ih =>
        intro rem ⟨s, hs, r', hrem⟩
        subst hrem
        have hstep : (nfToNSA g acceptEmpty).Reaches₁
            ⟨.ret, w, .botMarker :: (List.replicate m .botMarker ++ baseLeft), s.toToken :: r'⟩
            ⟨.ret, w, List.replicate m .botMarker ++ baseLeft, .botMarker :: s.toToken :: r'⟩ := by
          rw [reaches₁_iff_exists_action]
          refine ⟨s, r', none, w, .readMove .ret .up, rfl, rfl, ?_, rfl⟩
          rcases hs with rfl | ⟨f', rfl⟩ <;> simp [nfToNSA, nfTransitions]
        have hrec := ih (.botMarker :: s.toToken :: r')
          ⟨.botMarker, Or.inl rfl, s.toToken :: r', rfl⟩
        have hrep : List.replicate m StackToken.botMarker ++
            (.botMarker :: s.toToken :: r') =
            List.replicate (m + 1) StackToken.botMarker ++ (s.toToken :: r') := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrec
        simpa only [List.replicate_succ, List.cons_append] using (Reaches.single hstep).trans hrec
  exact hgen k (.sym (.inr (some f)) :: afterF)
    ⟨.sym (.inr (some f)), Or.inr ⟨f, rfl⟩, afterF, rfl⟩

/-- Compositional simulation semantics of a nonterminal `A` with flag stack `σ` generating `u`. -/
private def SimNT (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) (A : g.nt) (σ : List g.flag) (u : List T) : Prop :=
  ∀ (leftRest rightRest : List (StackToken (NFSym g))) (x : List T),
    RightRepresents rightRest σ →
    (nfToNSA g acceptEmpty).Reaches
      ⟨.exec, u ++ x, .topMarker :: leftRest, .sym (.inl A) :: rightRest⟩
      ⟨.ret, x, .topMarker :: leftRest, rightRest⟩

private def SimSym (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) : g.ISym → List T → Prop
  | .terminal a, u => u = [a]
  | .indexed A σ, u => SimNT g acceptEmpty A σ u

private def SimForm (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) : List g.ISym → List T → Prop
  | [], u => u = []
  | s :: rest, u =>
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧ SimSym g acceptEmpty s u₁ ∧ SimForm g acceptEmpty rest u₂

private theorem simForm_append {g : IndexedGrammar T} [Fintype g.nt] [Fintype g.flag]
    {acceptEmpty : Bool} {xs ys : List g.ISym} {u : List T} :
    SimForm g acceptEmpty (xs ++ ys) u ↔
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧ SimForm g acceptEmpty xs u₁ ∧ SimForm g acceptEmpty ys u₂ := by
  induction xs generalizing u with
  | nil =>
      simp only [List.nil_append, SimForm]
      constructor
      · intro h; exact ⟨[], u, rfl, rfl, h⟩
      · rintro ⟨u₁, u₂, rfl, rfl, h⟩; exact h
  | cons s xs ih =>
      simp only [List.cons_append, SimForm]
      constructor
      · rintro ⟨u₁, u_rest, rfl, hs, hrest⟩
        obtain ⟨u₂, u₃, rfl, hxs, hys⟩ := ih.mp hrest
        exact ⟨u₁ ++ u₂, u₃, by simp [List.append_assoc], ⟨u₁, u₂, rfl, hs, hxs⟩, hys⟩
      · rintro ⟨u₁₂, u₃, rfl, ⟨u₁, u₂, rfl, hs, hxs⟩, hys⟩
        exact ⟨u₁, u₂ ++ u₃, by simp [List.append_assoc], hs, ih.mpr ⟨u₂, u₃, rfl, hxs, hys⟩⟩

private theorem simForm_map_terminal {g : IndexedGrammar T} [Fintype g.nt] [Fintype g.flag]
    (acceptEmpty : Bool) (w : List T) :
    SimForm g acceptEmpty (w.map ISym.terminal) w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ⟨[a], w, rfl, rfl, ih⟩

private theorem nfRule_sound (g : IndexedGrammar T) [Fintype g.nt] [Fintype g.flag]
    [DecidableEq g.nt] (hNF : g.IsNormalForm) (acceptEmpty : Bool)
    {r : IRule T g.nt g.flag} (hr : r ∈ g.rules)
    {σ : List g.flag} {u : List T}
    (hform : SimForm g acceptEmpty (g.expandRhs r.rhs σ) u) :
    SimNT g acceptEmpty r.lhs
      (match r.consume with | none => σ | some f => f :: σ) u := by
  rcases hNF r hr with
    ⟨hc, B, C, hrhs, _, _⟩ |
    ⟨f, hc, B, hrhs, _⟩ |
    ⟨hc, B, f, hrhs, _⟩ |
    ⟨hc, a, hrhs⟩
  · -- Case 1: `A → B C`
    rw [hc]
    rw [hrhs] at hform
    simp only [expandRhs, List.map, SimForm, SimSym] at hform
    rcases hform with ⟨u₁, u₂₃, rfl, hB, u₂, u₃, rfl, hC, rfl⟩
    rw [List.append_nil]
    intro leftRest rightRest x hrep
    have h₁ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.exec, (u₁ ++ u₂) ++ x, .topMarker :: leftRest, .sym (.inl r.lhs) :: rightRest⟩
        ⟨.spawn B, (u₁ ++ u₂) ++ x, .topMarker :: leftRest, .sym (.inl C) :: rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inl r.lhs), rightRest, none, (u₁ ++ u₂) ++ x,
        .pushdown (.spawn B) [.inl C], rfl, rfl, ?_, rfl⟩
      left; left
      exact ⟨B, C, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩
    have h₂ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.spawn B, (u₁ ++ u₂) ++ x, .topMarker :: leftRest, .sym (.inl C) :: rightRest⟩
        ⟨.exec, u₁ ++ (u₂ ++ x), .topMarker :: .sym (.inl C) :: .topMarker :: leftRest,
          .sym (.inl B) :: .botMarker :: rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inl C), rightRest, none, (u₁ ++ u₂) ++ x,
        .createStack .exec [.inl B], rfl, rfl, ?_, ?_⟩
      · simp [nfToNSA, nfTransitions]
      · simp [applyAction, List.append_assoc]
    have hB_run := hB (.sym (.inl C) :: .topMarker :: leftRest) (.botMarker :: rightRest)
      (u₂ ++ x) (RightRepresents.cons_bot hrep)
    have h₃ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.ret, u₂ ++ x, .topMarker :: .sym (.inl C) :: .topMarker :: leftRest,
          .botMarker :: rightRest⟩
        ⟨.ret, u₂ ++ x, .topMarker :: leftRest, .sym (.inl C) :: rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.botMarker, rightRest, none, u₂ ++ x, .destroyStack .ret, rfl, rfl, ?_, rfl⟩
      simp [nfToNSA, nfTransitions]
    have h₄ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.ret, u₂ ++ x, .topMarker :: leftRest, .sym (.inl C) :: rightRest⟩
        ⟨.exec, u₂ ++ x, .topMarker :: leftRest, .sym (.inl C) :: rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inl C), rightRest, none, u₂ ++ x, .readMove .exec .stay, rfl, rfl, ?_, rfl⟩
      simp [nfToNSA, nfTransitions]
    have hC_run := hC leftRest rightRest x hrep
    exact (((((Reaches.single h₁).tail h₂).trans hB_run).tail h₃).tail h₄).trans hC_run
  · -- Case 2: `A f → B`
    rw [hc]
    rw [hrhs] at hform
    simp only [expandRhs, List.map, SimForm, SimSym] at hform
    rcases hform with ⟨u₁, u₂, rfl, hB, rfl⟩
    rw [List.append_nil]
    intro leftRest rightRest x hrep
    obtain ⟨k, afterF, hrr_eq, hafter⟩ := hrep.decompose_cons_flag
    subst hrr_eq
    have h₁ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.exec, u₁ ++ x, .topMarker :: leftRest,
          .sym (.inl r.lhs) :: (List.replicate k .botMarker ++ .sym (.inr (some f)) :: afterF)⟩
        ⟨.seek r.lhs, u₁ ++ x, .topMarker :: leftRest,
          List.replicate k .botMarker ++ .sym (.inr (some f)) :: afterF⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inl r.lhs), _, none, u₁ ++ x, .pushdown (.seek r.lhs) [], rfl, rfl, ?_, rfl⟩
      right; simp
    have h_down := seek_down_replicate g acceptEmpty r.lhs (u₁ ++ x) k
      (.topMarker :: leftRest) (.sym (.inr (some f)) :: afterF) (by simp)
    have h₂ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.seek r.lhs, u₁ ++ x, List.replicate k .botMarker ++ (.topMarker :: leftRest),
          .sym (.inr (some f)) :: afterF⟩
        ⟨.exec, u₁ ++ x,
          .topMarker :: .sym (.inr (some f)) ::
            (List.replicate k .botMarker ++ (.topMarker :: leftRest)),
          .sym (.inl B) :: .botMarker :: afterF⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inr (some f)), afterF, none, u₁ ++ x, .createStack .exec [.inl B],
        rfl, rfl, ?_, rfl⟩
      exact ⟨B, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩
    have hB_run := hB
      (.sym (.inr (some f)) :: (List.replicate k .botMarker ++ (.topMarker :: leftRest)))
      (.botMarker :: afterF) x (RightRepresents.cons_bot hafter)
    have h₃ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.ret, x,
          .topMarker :: .sym (.inr (some f)) ::
            (List.replicate k .botMarker ++ (.topMarker :: leftRest)),
          .botMarker :: afterF⟩
        ⟨.ret, x, List.replicate k .botMarker ++ (.topMarker :: leftRest),
          .sym (.inr (some f)) :: afterF⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.botMarker, afterF, none, x, .destroyStack .ret, rfl, rfl, ?_, rfl⟩
      simp [nfToNSA, nfTransitions]
    have h_up := ret_up_replicate g acceptEmpty x k (.topMarker :: leftRest) f afterF
    exact (((((Reaches.single h₁).trans h_down).tail h₂).trans hB_run).tail h₃).trans h_up
  · -- Case 3: `A → B f`
    rw [hc]
    rw [hrhs] at hform
    simp only [expandRhs, List.map, SimForm, SimSym] at hform
    rcases hform with ⟨u₁, u₂, rfl, hB, rfl⟩
    rw [List.append_nil]
    intro leftRest rightRest x hrep
    have h₁ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.exec, u₁ ++ x, .topMarker :: leftRest, .sym (.inl r.lhs) :: rightRest⟩
        ⟨.exec, u₁ ++ x, .topMarker :: leftRest,
          .sym (.inl B) :: .sym (.inr (some f)) :: rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inl r.lhs), rightRest, none, u₁ ++ x,
        .pushdown .exec [.inl B, .inr (some f)], rfl, rfl, ?_, rfl⟩
      left; right
      exact ⟨B, f, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩
    have hB_run := hB leftRest (.sym (.inr (some f)) :: rightRest) x
      (RightRepresents.cons_flag f hrep)
    have h₂ : (nfToNSA g acceptEmpty).Reaches₁
        ⟨.ret, x, .topMarker :: leftRest, .sym (.inr (some f)) :: rightRest⟩
        ⟨.ret, x, .topMarker :: leftRest, rightRest⟩ := by
      rw [reaches₁_iff_exists_action]
      refine ⟨.sym (.inr (some f)), rightRest, none, x, .pushdown .ret [], rfl, rfl, ?_, rfl⟩
      simp [nfToNSA, nfTransitions]
    exact ((Reaches.single h₁).trans hB_run).tail h₂
  · -- Case 4: `A → a`
    rw [hc]
    rw [hrhs] at hform
    simp only [expandRhs, List.map, SimForm, SimSym] at hform
    rcases hform with ⟨u₁, u₂, rfl, rfl, rfl⟩
    rw [List.append_nil]
    intro leftRest rightRest x _
    apply Reaches.single
    rw [reaches₁_iff_exists_action]
    refine ⟨.sym (.inl r.lhs), rightRest, some a, x, .pushdown .ret [], rfl, rfl, ?_, rfl⟩
    exact ⟨⟨r, hr, rfl, hc, hrhs⟩, rfl⟩

private theorem transforms_simForm_backward (g : IndexedGrammar T)
    [Fintype g.nt] [Fintype g.flag] [DecidableEq g.nt]
    (hNF : g.IsNormalForm) (acceptEmpty : Bool)
    {w₁ w₂ : List g.ISym} {u : List T}
    (ht : g.Transforms w₁ w₂) (hform₂ : SimForm g acceptEmpty w₂ u) :
    SimForm g acceptEmpty w₁ u := by
  obtain ⟨r, pre, suf, σ, hr, hlhs, hrhs⟩ := ht
  subst hrhs
  obtain ⟨u_pre_mid, u_suf, rfl, hpre_mid, hsuf⟩ := simForm_append.mp hform₂
  obtain ⟨u_pre, u_mid, rfl, hpre, hmid⟩ := simForm_append.mp hpre_mid
  have hlhs_sim := nfRule_sound g hNF acceptEmpty hr hmid
  cases hc : r.consume with
  | none =>
      rw [hc] at hlhs hlhs_sim
      subst hlhs
      refine simForm_append.mpr ⟨u_pre ++ u_mid, u_suf, rfl, ?_, hsuf⟩
      exact simForm_append.mpr ⟨u_pre, u_mid, rfl, hpre, ⟨u_mid, [], by simp, hlhs_sim, rfl⟩⟩
  | some f =>
      rw [hc] at hlhs hlhs_sim
      subst hlhs
      refine simForm_append.mpr ⟨u_pre ++ u_mid, u_suf, rfl, ?_, hsuf⟩
      exact simForm_append.mpr ⟨u_pre, u_mid, rfl, hpre, ⟨u_mid, [], by simp, hlhs_sim, rfl⟩⟩

private theorem generates_to_accepts (g : IndexedGrammar T)
    [Fintype g.nt] [Fintype g.flag] [DecidableEq g.nt]
    (hNF : g.IsNormalForm) (acceptEmpty : Bool) {w : List T}
    (hgen : g.Generates w) :
    w ∈ (nfToNSA g acceptEmpty).acceptsByEmptyStack := by
  have hback : ∀ {sf₁ sf₂ : List g.ISym},
      g.Derives sf₁ sf₂ → SimForm g acceptEmpty sf₂ w → SimForm g acceptEmpty sf₁ w := by
    intro sf₁ sf₂ hder
    induction hder with
    | refl => exact id
    | tail _ hstep ih =>
        intro h₂
        exact ih (transforms_simForm_backward g hNF acceptEmpty hstep h₂)
  have hinit_form := hback hgen (simForm_map_terminal acceptEmpty w)
  simp only [SimForm, SimSym] at hinit_form
  obtain ⟨u₁, u₂, hw_eq, hsimS, rfl⟩ := hinit_form
  rw [List.append_nil] at hw_eq
  subst u₁
  have h₀ : (nfToNSA g acceptEmpty).Reaches₁ ((nfToNSA g acceptEmpty).initConf w)
      ⟨.exec, w ++ [], [.topMarker], [.sym (.inl g.initial), .sym (.inr none), .botMarker]⟩ := by
    rw [reaches₁_iff_exists_action]
    refine ⟨.sym (.inr none), [.botMarker], none, w,
      .pushdown .exec [.inl g.initial, .inr none], rfl, rfl, ?_, ?_⟩
    · left; simp
    · simp [initConf, applyAction]
  have h_exec := hsimS [] [.sym (.inr none), .botMarker] [] RightRepresents.sentinel
  have h_fin₁ : (nfToNSA g acceptEmpty).Reaches₁
      ⟨.ret, [], [.topMarker], [.sym (.inr none), .botMarker]⟩
      ⟨.finish, [], [.topMarker], [.botMarker]⟩ := by
    rw [reaches₁_iff_exists_action]
    refine ⟨.sym (.inr none), [.botMarker], none, [], .pushdown .finish [], rfl, rfl, ?_, rfl⟩
    simp [nfToNSA, nfTransitions]
  have h_fin₂ : (nfToNSA g acceptEmpty).Reaches₁
      ⟨.finish, [], [.topMarker], [.botMarker]⟩
      ⟨.finish, [], [], []⟩ := by
    rw [reaches₁_iff_exists_action]
    refine ⟨.botMarker, [], none, [], .destroyStack .finish, rfl, rfl, ?_, rfl⟩
    simp [nfToNSA, nfTransitions]
  exact ⟨.finish, (((Reaches.single h₀).trans h_exec).tail h_fin₁).tail h_fin₂⟩

/-! ### Soundness: `w ∈ (nfToNSA g acceptEmpty).acceptsByEmptyStack → ... ∨ g.Generates w` -/

/-- Spine of enclosing nested-stack contexts around the active head position. -/
private inductive Context (g : IndexedGrammar T) where
  | root : Context g
  | pushFlag : Context g → g.flag → Context g
  | splitNT : Context g → g.nt → Context g
  | enteredFlag : Context g → ℕ → g.flag → List (StackToken (NFSym g)) → List g.flag → Context g

private def ctxLeft {g : IndexedGrammar T} : Context g → List (StackToken (NFSym g))
  | .root => [.topMarker]
  | .pushFlag ctx _ => ctxLeft ctx
  | .splitNT ctx C => .topMarker :: .sym (.inl C) :: ctxLeft ctx
  | .enteredFlag ctx k f _ _ =>
      .topMarker :: .sym (.inr (some f)) :: (List.replicate k .botMarker ++ ctxLeft ctx)

private def ctxRight {g : IndexedGrammar T} : Context g → List (StackToken (NFSym g))
  | .root => [.sym (.inr none), .botMarker]
  | .pushFlag ctx f => .sym (.inr (some f)) :: ctxRight ctx
  | .splitNT ctx _ => .botMarker :: ctxRight ctx
  | .enteredFlag _ _ _ afterF _ => .botMarker :: afterF

private def ctxFlags {g : IndexedGrammar T} : Context g → List g.flag
  | .root => []
  | .pushFlag ctx f => f :: ctxFlags ctx
  | .splitNT ctx _ => ctxFlags ctx
  | .enteredFlag _ _ _ _ σ' => σ'

private def ctxWaiting {g : IndexedGrammar T} : Context g → List g.ISym
  | .root => []
  | .pushFlag ctx _ => ctxWaiting ctx
  | .splitNT ctx C => ISym.indexed C (ctxFlags ctx) :: ctxWaiting ctx
  | .enteredFlag ctx _ _ _ _ => ctxWaiting ctx

private def CtxWF {g : IndexedGrammar T} : Context g → Prop
  | .root => True
  | .pushFlag ctx _ => CtxWF ctx
  | .splitNT ctx _ => CtxWF ctx
  | .enteredFlag ctx k f afterF σ' =>
      CtxWF ctx ∧
      ctxRight ctx = List.replicate k .botMarker ++ .sym (.inr (some f)) :: afterF ∧
      ctxFlags ctx = f :: σ'

omit [Fintype T] in
private theorem ctxLeft_starts_top {g : IndexedGrammar T} (ctx : Context g) :
    ∃ l', ctxLeft ctx = .topMarker :: l' := by
  induction ctx with
  | root => exact ⟨[], rfl⟩
  | pushFlag _ _ ih => exact ih
  | splitNT ctx C _ => exact ⟨_, rfl⟩
  | enteredFlag ctx k f _ _ _ => exact ⟨_, rfl⟩

omit [Fintype T] in
private theorem ctxRight_represents {g : IndexedGrammar T} {ctx : Context g}
    (hwf : CtxWF ctx) : RightRepresents (ctxRight ctx) (ctxFlags ctx) := by
  induction ctx with
  | root => exact RightRepresents.sentinel
  | pushFlag ctx f ih => exact RightRepresents.cons_flag f (ih hwf)
  | splitNT ctx C ih => exact RightRepresents.cons_bot (ih hwf)
  | enteredFlag ctx k f afterF σ' ih =>
      rcases hwf with ⟨hwf_sub, hdecomp, hflags⟩
      have hrep := ih hwf_sub
      rw [hdecomp, hflags] at hrep
      have hrem := RightRepresents.drop_replicate_bot k hrep
      cases hrem with
      | cons_flag _ hafter => exact RightRepresents.cons_bot hafter

/-- Forward reachability invariant mapping every post-`.init` configuration of `nfToNSA`
to its exact pending sentential form in `g`. -/
private inductive ExecInv {g : IndexedGrammar T} [Fintype g.nt] [Fintype g.flag]
    {acceptEmpty : Bool} : (nfToNSA g acceptEmpty).conf → List g.ISym → Prop where
  | exec (ctx : Context g) (A : g.nt) (w : List T) :
      CtxWF ctx →
      ExecInv ⟨.exec, w, ctxLeft ctx, .sym (.inl A) :: ctxRight ctx⟩
        (ISym.indexed A (ctxFlags ctx) :: ctxWaiting ctx)
  | spawn (ctx : Context g) (B C : g.nt) (w : List T) :
      CtxWF ctx →
      ExecInv ⟨.spawn B, w, ctxLeft ctx, .sym (.inl C) :: ctxRight ctx⟩
        (ISym.indexed B (ctxFlags ctx) :: ISym.indexed C (ctxFlags ctx) :: ctxWaiting ctx)
  | seek (ctx : Context g) (A : g.nt) (j : ℕ) (rem : List (StackToken (NFSym g))) (w : List T) :
      CtxWF ctx →
      ctxRight ctx = List.replicate j .botMarker ++ rem →
      ExecInv ⟨.seek A, w, List.replicate j .botMarker ++ ctxLeft ctx, rem⟩
        (ISym.indexed A (ctxFlags ctx) :: ctxWaiting ctx)
  | retCtx (ctx : Context g) (w : List T) :
      CtxWF ctx →
      ExecInv ⟨.ret, w, ctxLeft ctx, ctxRight ctx⟩ (ctxWaiting ctx)
  | retWaitNT (ctx : Context g) (C : g.nt) (w : List T) :
      CtxWF ctx →
      ExecInv ⟨.ret, w, ctxLeft ctx, .sym (.inl C) :: ctxRight ctx⟩
        (ISym.indexed C (ctxFlags ctx) :: ctxWaiting ctx)
  | retUp (ctx : Context g) (i : ℕ) (s : StackScanSym (NFSym g))
      (r' : List (StackToken (NFSym g))) (w : List T) :
      CtxWF ctx →
      (s = .botMarker ∨ ∃ f : g.flag, s = .sym (.inr (some f))) →
      ctxRight ctx = List.replicate i .botMarker ++ (s.toToken :: r') →
      ExecInv ⟨.ret, w, List.replicate i .botMarker ++ ctxLeft ctx, s.toToken :: r'⟩
        (ctxWaiting ctx)
  | finishWait (w : List T) :
      ExecInv ⟨.finish, w, [.topMarker], [.botMarker]⟩ []
  | done (w : List T) :
      ExecInv ⟨.finish, w, [], []⟩ []

private theorem execInv_step {g : IndexedGrammar T} [Fintype g.nt] [Fintype g.flag]
    {acceptEmpty : Bool} {c₁ c₂ : (nfToNSA g acceptEmpty).conf} {sf₁ : List g.ISym}
    (hinv : ExecInv c₁ sf₁) (hstep : (nfToNSA g acceptEmpty).Reaches₁ c₁ c₂) :
    ∃ (u : List T) (sf₂ : List g.ISym),
      c₁.input = u ++ c₂.input ∧
      ExecInv c₂ sf₂ ∧
      g.Derives sf₁ (u.map ISym.terminal ++ sf₂) := by
  obtain ⟨scanSym, rightRest, a?, w', act, hright, hinp, htr, happ⟩ :=
    reaches₁_iff_exists_action.mp hstep
  rcases hinv with
    @⟨ctx, A, w, hwf⟩ |
    @⟨ctx, B, C, w, hwf⟩ |
    @⟨ctx, A, j, rem, w, hwf, hdecomp⟩ |
    @⟨ctx, w, hwf⟩ |
    @⟨ctx, C, w, hwf⟩ |
    @⟨ctx, i, s_up, r_up, w, hwf, hs_up, hdecomp⟩ |
    @⟨w⟩ |
    @⟨w⟩
  · -- 1. `ExecInv.exec`
    dsimp only at hright hinp htr happ ⊢
    have hs : scanSym = .sym (.inl A) :=
      StackScanSym.toToken_injective (List.cons.inj hright).1.symm
    have hrr : rightRest = ctxRight ctx := (List.cons.inj hright).2.symm
    subst hs hrr
    obtain ⟨l', hleft⟩ := ctxLeft_starts_top ctx
    cases a? with
    | some a =>
        rcases htr with ⟨⟨r, hr, rfl, hc, hrhs⟩, rfl⟩
        rw [hleft] at happ
        simp [applyAction, ← hleft] at happ
        subst happ
        refine ⟨[a], ctxWaiting ctx, hinp, ExecInv.retCtx ctx w' hwf, ?_⟩
        apply IndexedGrammar.deri_of_tran
        refine ⟨r, [], ctxWaiting ctx, ctxFlags ctx, hr, ?_, ?_⟩
        · simp [hc]
        · simp [hrhs, expandRhs]
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        rcases htr with (⟨B, C, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩ |
          ⟨B, f, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩) | rfl
        · -- Binary rule `A → B C`
          rw [hleft] at happ
          simp [applyAction, ← hleft] at happ
          subst happ
          refine ⟨[], ISym.indexed B (ctxFlags ctx) :: ISym.indexed C (ctxFlags ctx) ::
            ctxWaiting ctx, rfl, ExecInv.spawn ctx B C w hwf, ?_⟩
          apply IndexedGrammar.deri_of_tran
          refine ⟨r, [], ctxWaiting ctx, ctxFlags ctx, hr, ?_, ?_⟩
          · simp [hc]
          · simp [hrhs, expandRhs]
        · -- Push rule `A → B f`
          rw [hleft] at happ
          simp [applyAction, ← hleft] at happ
          subst happ
          refine ⟨[], ISym.indexed B (f :: ctxFlags ctx) :: ctxWaiting ctx,
            rfl, ExecInv.exec (.pushFlag ctx f) B w hwf, ?_⟩
          apply IndexedGrammar.deri_of_tran
          refine ⟨r, [], ctxWaiting ctx, ctxFlags ctx, hr, ?_, ?_⟩
          · simp [hc]
          · simp [hrhs, expandRhs]
        · -- Seek entry
          rw [hleft] at happ
          simp [applyAction, ← hleft] at happ
          subst happ
          have hseek := ExecInv.seek (acceptEmpty := acceptEmpty) ctx A 0 (ctxRight ctx) w hwf
            (by simp)
          simp only [List.replicate_zero, List.nil_append] at hseek
          exact ⟨[], _, rfl, hseek, IndexedGrammar.deri_self _ _⟩
  · -- 2. `ExecInv.spawn`
    dsimp only at hright hinp htr happ ⊢
    have hs : scanSym = .sym (.inl C) :=
      StackScanSym.toToken_injective (List.cons.inj hright).1.symm
    have hrr : rightRest = ctxRight ctx := (List.cons.inj hright).2.symm
    subst hs rightRest
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp [nfToNSA, nfTransitions] at htr
        subst htr
        simp only [optToList, List.nil_append] at hinp
        subst w'
        simp [applyAction] at happ
        subst happ
        exact ⟨[], _, rfl, ExecInv.exec (.splitNT ctx C) B w hwf,
          IndexedGrammar.deri_self _ _⟩
  · -- 3. `ExecInv.seek`
    dsimp only at hright hinp htr happ ⊢
    subst rem
    have hrep_full := ctxRight_represents hwf
    rw [hdecomp] at hrep_full
    have hrep_rem := RightRepresents.drop_replicate_bot j hrep_full
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        cases scanSym with
        | botMarker =>
            simp [nfToNSA, nfTransitions] at htr
            subst htr
            rcases rightRest with _ | ⟨nextTok, r''⟩
            · simp [applyAction] at happ
            · simp [applyAction] at happ
              subst happ
              have hseek' : ExecInv (acceptEmpty := acceptEmpty)
                  ⟨.seek A, w, .botMarker :: (List.replicate j .botMarker ++ ctxLeft ctx),
                    nextTok :: r''⟩
                  (ISym.indexed A (ctxFlags ctx) :: ctxWaiting ctx) := by
                have hrep_eq :
                    (.botMarker :: (List.replicate j .botMarker ++ ctxLeft ctx)) =
                      List.replicate (j + 1) .botMarker ++ ctxLeft ctx := by
                  simp [List.replicate_succ]
                rw [hrep_eq]
                exact ExecInv.seek ctx A (j + 1) (nextTok :: r'') w hwf (by
                  rw [hdecomp, List.replicate_succ', List.append_assoc, List.singleton_append]
                  rfl)
              exact ⟨[], _, rfl, hseek', IndexedGrammar.deri_self _ _⟩
        | sym x =>
            rcases x with D | (_ | f)
            · simp [nfToNSA, nfTransitions] at htr
            · simp [nfToNSA, nfTransitions] at htr
            · obtain ⟨B, ⟨r, hr, rfl, hc, hrhs⟩, rfl⟩ := htr
              simp [applyAction] at happ
              subst happ
              have hinv_flag :
                  ∀ {fls : List g.flag},
                    RightRepresents (.sym (.inr (some f)) :: rightRest) fls →
                    ∃ σ', fls = f :: σ' := by
                intro fls hr_fls
                cases hr_fls with
                | cons_flag _ _ => exact ⟨_, rfl⟩
              obtain ⟨σ', hflags_eq⟩ := hinv_flag hrep_rem
              let ctx' : Context g := .enteredFlag ctx j f rightRest σ'
              have hwf' : CtxWF ctx' := ⟨hwf, hdecomp, hflags_eq⟩
              refine ⟨[], ISym.indexed B σ' :: ctxWaiting ctx, rfl,
                ExecInv.exec ctx' B w hwf', ?_⟩
              rw [hflags_eq]
              apply IndexedGrammar.deri_of_tran
              refine ⟨r, [], ctxWaiting ctx, σ', hr, ?_, ?_⟩
              · simp [hc]
              · simp [hrhs, expandRhs]
  · -- 4. `ExecInv.retCtx`
    dsimp only at hright hinp htr happ ⊢
    obtain ⟨l', hleft⟩ := ctxLeft_starts_top ctx
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        cases ctx with
        | root =>
            dsimp [ctxLeft, ctxRight] at hright happ
            have hs : scanSym = .sym (.inr none) :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = [.botMarker] := (List.cons.inj hright).2.symm
            subst hs rightRest
            simp [nfToNSA, nfTransitions] at htr
            subst htr
            simp [applyAction] at happ
            subst happ
            exact ⟨[], [], rfl, ExecInv.finishWait w, IndexedGrammar.deri_self _ _⟩
        | pushFlag ctx' f =>
            dsimp [ctxLeft, ctxRight] at hright hleft happ
            have hs : scanSym = .sym (.inr (some f)) :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = ctxRight ctx' := (List.cons.inj hright).2.symm
            subst hs rightRest
            simp [nfToNSA, nfTransitions] at htr
            rcases htr with rfl | rfl
            · rw [hleft] at happ
              simp [applyAction, ← hleft] at happ
              subst happ
              exact ⟨[], ctxWaiting ctx', rfl, ExecInv.retCtx ctx' w hwf,
                IndexedGrammar.deri_self _ _⟩
            · rw [hleft] at happ
              simp [applyAction] at happ
        | splitNT ctx' C =>
            dsimp [ctxLeft, ctxRight] at hright happ
            have hs : scanSym = .botMarker :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = ctxRight ctx' := (List.cons.inj hright).2.symm
            subst hs rightRest
            simp [nfToNSA, nfTransitions] at htr
            rcases htr with rfl | rfl
            · simp [applyAction, afterDestroy] at happ
              subst happ
              exact ⟨[], _, rfl, ExecInv.retWaitNT ctx' C w hwf,
                IndexedGrammar.deri_self _ _⟩
            · simp [applyAction] at happ
        | enteredFlag ctx' k f afterF σ' =>
            dsimp [ctxLeft, ctxRight] at hright happ
            rcases hwf with ⟨hwf', hdecomp', _⟩
            have hs : scanSym = .botMarker :=
              StackScanSym.toToken_injective (List.cons.inj hright).1.symm
            have hrr : rightRest = afterF := (List.cons.inj hright).2.symm
            subst hs rightRest
            simp [nfToNSA, nfTransitions] at htr
            rcases htr with rfl | rfl
            · simp [applyAction, afterDestroy] at happ
              subst happ
              exact ⟨[], ctxWaiting ctx', rfl,
                ExecInv.retUp ctx' k (.sym (.inr (some f))) afterF w hwf'
                  (Or.inr ⟨f, rfl⟩) hdecomp',
                IndexedGrammar.deri_self _ _⟩
            · simp [applyAction] at happ
  · -- 5. `ExecInv.retWaitNT`
    dsimp only at hright hinp htr happ ⊢
    have hs : scanSym = .sym (.inl C) :=
      StackScanSym.toToken_injective (List.cons.inj hright).1.symm
    have hrr : rightRest = ctxRight ctx := (List.cons.inj hright).2.symm
    subst hs rightRest
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        simp [nfToNSA, nfTransitions] at htr
        subst htr
        simp [applyAction] at happ
        subst happ
        exact ⟨[], _, rfl, ExecInv.exec ctx C w hwf, IndexedGrammar.deri_self _ _⟩
  · -- 6. `ExecInv.retUp`
    dsimp only at hright hinp htr happ ⊢
    have hs : scanSym = s_up :=
      StackScanSym.toToken_injective (List.cons.inj hright).1.symm
    have hrr : rightRest = r_up := (List.cons.inj hright).2.symm
    subst hs rightRest
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        cases i with
        | zero =>
            simp only [List.replicate_zero, List.nil_append] at hdecomp happ
            obtain ⟨l', hleft⟩ := ctxLeft_starts_top ctx
            rcases hs_up with rfl | ⟨f, rfl⟩
            · simp [nfToNSA, nfTransitions] at htr
              rcases htr with rfl | rfl
              · cases ctx with
                | root => simp [ctxRight] at hdecomp
                | pushFlag _ _ => simp [ctxRight] at hdecomp
                | splitNT ctx' C =>
                    dsimp [ctxLeft, ctxRight] at hdecomp happ
                    have hr_eq := (List.cons.inj hdecomp).2
                    subst r_up
                    simp [applyAction, afterDestroy] at happ
                    subst happ
                    exact ⟨[], _, rfl, ExecInv.retWaitNT ctx' C w hwf,
                      IndexedGrammar.deri_self _ _⟩
                | enteredFlag ctx' k' f' afterF' σ'' =>
                    dsimp [ctxLeft, ctxRight] at hdecomp happ
                    rcases hwf with ⟨hwf', hdecomp', _⟩
                    have hr_eq := (List.cons.inj hdecomp).2
                    subst r_up
                    simp [applyAction, afterDestroy] at happ
                    subst happ
                    exact ⟨[], _, rfl,
                      ExecInv.retUp ctx' k' (.sym (.inr (some f'))) afterF' w hwf'
                        (Or.inr ⟨f', rfl⟩) hdecomp',
                      IndexedGrammar.deri_self _ _⟩
              · rw [hleft] at happ
                simp [applyAction] at happ
            · simp [nfToNSA, nfTransitions] at htr
              rcases htr with rfl | rfl
              · cases ctx with
                | root => simp [ctxRight] at hdecomp
                | splitNT _ _ => simp [ctxRight] at hdecomp
                | enteredFlag _ _ _ _ _ => simp [ctxRight] at hdecomp
                | pushFlag ctx' f' =>
                    dsimp [ctxLeft, ctxRight] at hdecomp hleft happ
                    have hr_eq := (List.cons.inj hdecomp).2
                    subst r_up
                    rw [hleft] at happ
                    simp [applyAction, ← hleft] at happ
                    subst happ
                    exact ⟨[], _, rfl, ExecInv.retCtx ctx' w hwf,
                      IndexedGrammar.deri_self _ _⟩
              · rw [hleft] at happ
                simp [applyAction] at happ
        | succ m =>
            simp only [List.replicate_succ, List.cons_append] at happ
            rcases hs_up with rfl | ⟨f, rfl⟩
            · simp [nfToNSA, nfTransitions] at htr
              rcases htr with rfl | rfl
              · simp [applyAction] at happ
              · simp [applyAction] at happ
                subst happ
                exact ⟨[], _, rfl,
                  ExecInv.retUp ctx m .botMarker (.botMarker :: r_up) w hwf (Or.inl rfl) (by
                    rw [hdecomp, List.replicate_succ', List.append_assoc, List.singleton_append]
                    rfl),
                  IndexedGrammar.deri_self _ _⟩
            · simp [nfToNSA, nfTransitions] at htr
              rcases htr with rfl | rfl
              · simp [applyAction] at happ
              · simp [applyAction] at happ
                subst happ
                exact ⟨[], _, rfl,
                  ExecInv.retUp ctx m .botMarker (.sym (.inr (some f)) :: r_up) w hwf
                    (Or.inl rfl) (by
                      rw [hdecomp, List.replicate_succ', List.append_assoc, List.singleton_append]
                      rfl),
                  IndexedGrammar.deri_self _ _⟩
  · -- 7. `ExecInv.finishWait`
    dsimp only at hright hinp htr happ ⊢
    have hs : scanSym = .botMarker :=
      StackScanSym.toToken_injective (List.cons.inj hright).1.symm
    have hrr : rightRest = [] := (List.cons.inj hright).2.symm
    subst hs rightRest
    cases a? with
    | some a => simp [nfToNSA, nfTransitions] at htr
    | none =>
        simp only [optToList, List.nil_append] at hinp
        subst w'
        simp [nfToNSA, nfTransitions] at htr
        subst htr
        simp [applyAction, afterDestroy] at happ
        subst happ
        exact ⟨[], [], rfl, ExecInv.done w, IndexedGrammar.deri_self _ _⟩
  · -- 8. `ExecInv.done`
    dsimp only at hright
    cases hright

private theorem execInv_right_eq_nil_imp_sf_nil {g : IndexedGrammar T}
    [Fintype g.nt] [Fintype g.flag] {acceptEmpty : Bool}
    {c : (nfToNSA g acceptEmpty).conf} {sf : List g.ISym}
    (hinv : ExecInv c sf) (hr : c.right = []) : sf = [] := by
  rcases hinv with
    @⟨ctx, A, w, _⟩ |
    @⟨ctx, B, C, w, _⟩ |
    @⟨ctx, A, j, rem, w, hwf, hdecomp⟩ |
    @⟨ctx, w, hwf⟩ |
    @⟨ctx, C, w, _⟩ |
    @⟨ctx, i, s_up, r_up, w, _⟩ |
    @⟨w⟩ |
    @⟨w⟩
  · cases hr
  · cases hr
  · dsimp only at hr
    subst hr
    have hrep := RightRepresents.drop_replicate_bot j (hdecomp ▸ ctxRight_represents hwf)
    exact False.elim (hrep.ne_nil rfl)
  · dsimp only at hr
    exact False.elim ((ctxRight_represents hwf).ne_nil hr)
  · cases hr
  · cases hr
  · cases hr
  · rfl

private theorem accepts_to_generates (g : IndexedGrammar T)
    [Fintype g.nt] [Fintype g.flag] (acceptEmpty : Bool) {w : List T}
    (hacc : w ∈ (nfToNSA g acceptEmpty).acceptsByEmptyStack) :
    (acceptEmpty = true ∧ w = []) ∨ g.Generates w := by
  rcases hacc with ⟨q, hreach⟩
  obtain ⟨n, hn⟩ := reaches_iff_reachesIn.mp hreach
  cases n with
  | zero =>
      have heq := reachesIn_zero hn
      simp [initConf] at heq
  | succ n =>
      obtain ⟨c₁, hc₁, hrest⟩ := reachesIn_iff_split_first.mpr hn
      obtain ⟨scanSym, rightRest, a?, w', act, hright, hinp, htr, happ⟩ :=
        reaches₁_iff_exists_action.mp (reaches₁_iff_reachesIn_one.mpr hc₁)
      dsimp only [initConf] at hright hinp htr happ
      have hs : scanSym = .sym (.inr none) :=
        StackScanSym.toToken_injective (List.cons.inj hright).1.symm
      have hrr : rightRest = [.botMarker] := (List.cons.inj hright).2.symm
      subst hs hrr
      cases a? with
      | some a => simp [nfToNSA, nfTransitions] at htr
      | none =>
          simp only [optToList, List.nil_append] at hinp
          subst hinp
          dsimp only [nfToNSA, nfTransitions] at htr
          rcases htr with h_exec | h_eps
          · simp at h_exec
            subst h_exec
            simp [applyAction] at happ
            subst happ
            -- Run from `ExecInv.exec .root g.initial w`!
            have hrun : ∀ {c : (nfToNSA g acceptEmpty).conf},
                (nfToNSA g acceptEmpty).Reaches
                  ⟨.exec, w, [.topMarker], [.sym (.inl g.initial), .sym (.inr none), .botMarker]⟩
                  c →
                ∃ (u : List T) (sf : List g.ISym),
                  w = u ++ c.input ∧
                  ExecInv c sf ∧
                  g.Derives [ISym.indexed g.initial []] (u.map ISym.terminal ++ sf) := by
              intro c hc
              induction hc with
              | refl =>
                  exact ⟨[], [ISym.indexed g.initial []], rfl,
                    ExecInv.exec .root g.initial w trivial, IndexedGrammar.deri_self _ _⟩
              | @tail c_mid c_next _ hstep ih =>
                  obtain ⟨u₁, sf₁, hw₁, hinv₁, hder₁⟩ := ih
                  obtain ⟨u₂, sf₂, hinp₂, hinv₂, hder₂⟩ := execInv_step hinv₁ hstep
                  refine ⟨u₁ ++ u₂, sf₂, by simp [hw₁, hinp₂, List.append_assoc], hinv₂, ?_⟩
                  have hext := IndexedGrammar.deri_with_prefix
                    (u₁.map ISym.terminal) hder₂
                  simpa [List.map_append, List.append_assoc] using hder₁.trans hext
            obtain ⟨u, sf, hw_eq, hinv_end, hder_end⟩ :=
              hrun (reaches_of_reachesIn hrest)
            have hsf_nil := execInv_right_eq_nil_imp_sf_nil hinv_end rfl
            subst hsf_nil
            simp only [List.append_nil] at hw_eq hder_end
            subst hw_eq
            exact Or.inr hder_end
          · split_ifs at h_eps with hacc_emp
            · simp at h_eps
              subst h_eps
              simp [applyAction] at happ
              subst happ
              have hfin : ∀ {c : (nfToNSA g acceptEmpty).conf},
                  (nfToNSA g acceptEmpty).Reaches
                    ⟨.finish, w, [.topMarker], [.botMarker]⟩ c →
                  c.state = .finish ∧ c.input = w := by
                intro c hc
                induction hc with
                | refl => exact ⟨rfl, rfl⟩
                | @tail c_mid c_next _ hstep ih =>
                    rcases ih with ⟨hst, hinp_mid⟩
                    obtain ⟨s', _, a?', w'', act', _, hinp', htr', happ'⟩ :=
                      reaches₁_iff_exists_action.mp hstep
                    rw [hst] at htr'
                    cases a?' with
                    | some a => simp [nfToNSA, nfTransitions] at htr'
                    | none =>
                        cases s' with
                        | sym _ => simp [nfToNSA, nfTransitions] at htr'
                        | botMarker =>
                            simp [nfToNSA, nfTransitions] at htr'
                            subst htr'
                            have hw_next := applyAction_input happ'
                            simp only [optToList, List.nil_append] at hinp'
                            have hst_next : c_next.state = .finish := by
                              rcases hlr_mid : c_mid.leftRev with _ | ⟨hd, tl⟩
                              · rw [hlr_mid] at happ'; simp [applyAction] at happ'
                              · rw [hlr_mid] at happ'
                                cases hd <;> simp [applyAction] at happ'
                                subst c_next
                                cases tl <;> rfl
                            exact ⟨hst_next, hw_next.trans (hinp'.symm.trans hinp_mid)⟩
              have ⟨_, hw_nil⟩ := hfin (reaches_of_reachesIn hrest)
              exact Or.inl ⟨hacc_emp, hw_nil.symm⟩
            · exact False.elim h_eps

private theorem acceptEmpty_nil_mem (g : IndexedGrammar T)
    [Fintype g.nt] [Fintype g.flag] :
    ([] : List T) ∈ (nfToNSA g true).acceptsByEmptyStack := by
  have h₁ : (nfToNSA g true).Reaches₁ ((nfToNSA g true).initConf [])
      ⟨.finish, [], [.topMarker], [.botMarker]⟩ := by
    rw [reaches₁_iff_exists_action]
    refine ⟨.sym (.inr none), [.botMarker], none, [], .pushdown .finish [], rfl, rfl, ?_, rfl⟩
    right; simp
  have h₂ : (nfToNSA g true).Reaches₁
      ⟨.finish, [], [.topMarker], [.botMarker]⟩
      ⟨.finish, [], [], []⟩ := by
    rw [reaches₁_iff_exists_action]
    refine ⟨.botMarker, [], none, [], .destroyStack .finish, rfl, rfl, ?_, rfl⟩
    simp [nfToNSA, nfTransitions]
  exact ⟨.finish, (Reaches.single h₁).tail h₂⟩

public theorem nfToNSA_accepts_iff (g : IndexedGrammar T)
    [Fintype g.nt] [Fintype g.flag] [DecidableEq g.nt]
    (hNF : g.IsNormalForm) (acceptEmpty : Bool) (w : List T) :
    w ∈ (nfToNSA g acceptEmpty).acceptsByEmptyStack ↔
      (acceptEmpty = true ∧ w = []) ∨ g.Generates w := by
  constructor
  · exact accepts_to_generates g acceptEmpty
  · rintro (⟨rfl, rfl⟩ | hgen)
    · exact acceptEmpty_nil_mem g
    · exact generates_to_accepts g hNF acceptEmpty hgen

end NormalFormSimulation

end IndexedToNSA

/-! ### Top-Level Theorem: `is_Indexed L → is_NSA L` -/

section TopLevel

open NSA IndexedGrammar IndexedToNSA

variable {T : Type} [Fintype T]

/-- Every indexed language over a finite terminal alphabet is accepted by some one-way
nested stack automaton via empty-stack acceptance. -/
public theorem is_NSA_of_is_Indexed {L : Language T} (hL : is_Indexed L) :
    is_NSA L := by
  classical
  by_cases hneT : Nonempty T
  · have : Inhabited T := Classical.inhabited_of_nonempty hneT
    obtain ⟨g₀, rfl⟩ := hL
    obtain ⟨g, hnt, hflag, hdec, hNF, hgen_nonempty⟩ :=
      g₀.exists_finiteSupport_normalForm_nonempty
    let acceptEmpty : Bool := decide ([] ∈ g₀.Language)
    refine ⟨NFState g.nt, NFSym g, inferInstance, inferInstance,
      nfToNSA g acceptEmpty, ?_⟩
    ext w
    rw [nfToNSA_accepts_iff g hNF acceptEmpty w]
    by_cases hw : w = []
    · subst hw
      have hnot_nil : ¬ g.Generates [] :=
        g.not_generates_nil_of_noEpsilon (g.noEpsilon_of_isNormalForm hNF)
      simp [acceptEmpty, hnot_nil]
    · simp only [hw, and_false, false_or]
      exact hgen_nonempty w hw
  · -- Empty terminal alphabet `T`: the only `List T` is `[]`!
    have hisEmpty : IsEmpty T := not_nonempty_iff.mp hneT
    by_cases hnil : ([] : List T) ∈ L
    · refine ⟨Bool, PUnit, inferInstance, inferInstance, epsLangNSA T, ?_⟩
      rw [epsLangNSA_accepts]
      ext w
      cases w with
      | nil =>
          change ([] = []) ↔ [] ∈ L
          simp [hnil]
      | cons a _ => exact False.elim (hisEmpty.false a)
    · refine ⟨PUnit, PUnit, inferInstance, inferInstance, emptyLangNSA T, ?_⟩
      rw [emptyLangNSA_accepts]
      ext w
      cases w with
      | nil =>
          change False ↔ [] ∈ L
          simp [hnil]
      | cons a _ => exact False.elim (hisEmpty.false a)

end TopLevel
