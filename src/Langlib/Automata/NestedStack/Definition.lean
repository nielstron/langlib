module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Basic
@[expose]
public section

/-! # One-Way Nested Stack Automata

This file formalizes one-way nondeterministic nested stack automata (NSAs) following
Aho (1969), "Nested Stack Automata", *JACM* 16(3):383–406.

The nested stack tape is represented without index arithmetic as a two-list zipper
`(leftRev, right)` over `StackToken S`:
- `StackToken.topMarker` (`$`) marks the top of a stack (stored immediately to the left
  of the top cell, i.e. at the head of `leftRev` when scanning the top of a stack).
- `StackToken.sym Z` represents a stack symbol `Z : S`.
- `StackToken.botMarker` (`¢`) marks the bottom of a stack.

In configuration `⟨q, input, leftRev, right⟩`, the stack head scans `right.head?`, with
the tokens strictly above/left of the head stored in reverse order in `leftRev` and the
tokens strictly below/right of the head stored in `right.tail`.

## Main declarations

- `StackToken`, `StackDir`, `StackScanSym`, `NSAAction`
- `NSA` — one-way nested stack automaton structure
- `NSA.conf`, `NSA.step`, `NSA.Reaches₁`, `NSA.Reaches`, `NSA.ReachesIn`
- `NSA.acceptsByEmptyStack`, `NSA.acceptsByFinalState`
- `NSA.is_NSA_emptyStack`, `NSA.is_NSA`, `NSA.is_NSA_finalState`
- `NSA.EmptyStackClass`, `NSA.Class`, `NSA.FinalStateClass`
- `NSA.TapeWF` — structural well-formedness invariants of reachable nested-stack tapes
-/

/-- Tokens appearing on the nested stack tape of an NSA:
`topMarker` (`$`), stack symbols `sym Z`, and `botMarker` (`¢`). -/
public inductive StackToken (S : Type) where
  | topMarker : StackToken S
  | sym : S → StackToken S
  | botMarker : StackToken S
deriving DecidableEq, Repr

/-- Movement direction of the stack head in stack-reading mode. -/
public inductive StackDir where
  | up : StackDir
  | stay : StackDir
  | down : StackDir
deriving DecidableEq, Repr

public instance : Fintype StackDir where
  elems := {.up, .stay, .down}
  complete d := by cases d <;> simp

/-- The token scanned under the stack head in any non-empty configuration:
either a stack symbol `sym Z` or a bottom marker `botMarker` (`¢`). -/
public inductive StackScanSym (S : Type) where
  | sym : S → StackScanSym S
  | botMarker : StackScanSym S
deriving DecidableEq, Repr

namespace StackScanSym

/-- Embed a scanned symbol as a `StackToken`. -/
public def toToken {S : Type} : StackScanSym S → StackToken S
  | .sym s => .sym s
  | .botMarker => .botMarker

@[simp]
public theorem toToken_sym {S : Type} (s : S) :
    (StackScanSym.sym s).toToken = StackToken.sym s := rfl

@[simp]
public theorem toToken_botMarker {S : Type} :
    (StackScanSym.botMarker : StackScanSym S).toToken = StackToken.botMarker := rfl

@[simp]
public theorem toToken_ne_topMarker {S : Type} (s : StackScanSym S) :
    s.toToken ≠ StackToken.topMarker := by
  cases s <;> simp [toToken]

public theorem toToken_injective {S : Type} :
    Function.Injective (@toToken S) := by
  intro a b h
  cases a <;> cases b <;> simp [toToken] at h ⊢
  exact h

end StackScanSym

public instance {S : Type} [Fintype S] : Fintype (StackScanSym S) :=
  Fintype.ofEquiv (Option S)
    { toFun := fun
        | some s => .sym s
        | none => .botMarker
      invFun := fun
        | .sym s => some s
        | .botMarker => none
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Elementary transition actions of a one-way nested stack automaton (Aho 1969, §2):
- `pushdown nextState push`: at the top of a stack (`$` to the left, scanning `sym Z`),
  replaces `Z` by `push`.
- `readMove nextState dir`: moves the stack head `up` (blocked at `$`), `stay`, or `down`
  (blocked past the outermost `¢`).
- `createStack nextState initStack`: when scanning `sym Z`, creates a new embedded stack
  `[$, initStack..., ¢]` immediately below `Z` and places the head at the top of the new stack.
- `destroyStack nextState`: when scanning an empty stack (`[$, ↑ ¢]`), erases `[$, ¢]` and
  returns the stack head to the creator cell immediately above `[$, ¢]` (or empties the tape
  if destroying the outermost stack). -/
public inductive NSAAction (Q S : Type) where
  | pushdown (nextState : Q) (push : List S)
  | readMove (nextState : Q) (dir : StackDir)
  | createStack (nextState : Q) (initStack : List S)
  | destroyStack (nextState : Q)
deriving DecidableEq, Repr

/-- A one-way nondeterministic nested stack automaton over state type `Q`, terminal
alphabet `T`, and stack alphabet `S`. -/
public structure NSA (Q T S : Type) [Fintype Q] [Fintype T] [Fintype S] where
  initial_state : Q
  start_symbol : S
  final_states : Set Q
  transitions : Q → Option T → StackScanSym S → Set (NSAAction Q S)
  finite : ∀ (q : Q) (a? : Option T) (s : StackScanSym S), (transitions q a? s).Finite

namespace NSA

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Instantaneous configuration of an NSA: control state, remaining input, reversed prefix
strictly left/above the stack head, and suffix at/below the stack head. -/
@[ext]
public structure conf (M : NSA Q T S) where
  state : Q
  input : List T
  leftRev : List (StackToken S)
  right : List (StackToken S)

variable {M : NSA Q T S}

namespace conf

/-- Append unconsumed input `x` to the right of `r.input`. -/
public abbrev appendInput (r : conf M) (x : List T) : conf M :=
  ⟨r.state, r.input ++ x, r.leftRev, r.right⟩

end conf

/-- Initial configuration of `M` on input word `w`:
state `initial_state`, scanning `start_symbol` at the top of `[$, start_symbol, ¢]`. -/
public def initConf (M : NSA Q T S) (w : List T) : conf M :=
  ⟨M.initial_state, w, [.topMarker], [.sym M.start_symbol, .botMarker]⟩

/-- Resulting configuration after `destroyStack nextState` erases `[$, ¢]` with remaining
input `w'`, `leftRest` strictly left of `$`, and `rightRest` strictly right of `¢`. -/
public def afterDestroy (nextState : Q) (w' : List T)
    (leftRest rightRest : List (StackToken S)) : conf M :=
  match leftRest with
  | [] => ⟨nextState, w', [], rightRest⟩
  | prev :: l'' => ⟨nextState, w', l'', prev :: rightRest⟩

/-- Apply a single `NSAAction` to `(leftRev, scanSym, rightRest)` with remaining input `w'`,
returning `some c₂` when the action's structural side-condition holds and `none` otherwise. -/
public def applyAction (act : NSAAction Q S) (w' : List T)
    (leftRev : List (StackToken S)) (scanSym : StackScanSym S)
    (rightRest : List (StackToken S)) : Option (conf M) :=
  match act with
  | .pushdown nextState push =>
      match leftRev, scanSym with
      | .topMarker :: leftRest, .sym _ =>
          some ⟨nextState, w', .topMarker :: leftRest, push.map .sym ++ rightRest⟩
      | _, _ => none
  | .readMove nextState dir =>
      match dir with
      | .stay =>
          some ⟨nextState, w', leftRev, scanSym.toToken :: rightRest⟩
      | .down =>
          match rightRest with
          | [] => none
          | nextTok :: r'' =>
              some ⟨nextState, w', scanSym.toToken :: leftRev, nextTok :: r''⟩
      | .up =>
          match leftRev with
          | [] => none
          | .topMarker :: _ => none
          | prev :: leftRest =>
              some ⟨nextState, w', leftRest, prev :: scanSym.toToken :: rightRest⟩
  | .createStack nextState initStack =>
      match scanSym with
      | .sym Z =>
          some ⟨nextState, w', .topMarker :: .sym Z :: leftRev,
            initStack.map .sym ++ (.botMarker :: rightRest)⟩
      | .botMarker => none
  | .destroyStack nextState =>
      match leftRev, scanSym with
      | .topMarker :: leftRest, .botMarker =>
          some (afterDestroy nextState w' leftRest rightRest)
      | _, _ => none

/-- Decode the head token of `right` into `StackScanSym S` (`none` if `topMarker`). -/
public def decodeScanSym {S : Type} : StackToken S → Option (StackScanSym S)
  | .sym Z => some (.sym Z)
  | .botMarker => some .botMarker
  | .topMarker => none

@[simp]
public theorem decodeScanSym_toToken {S : Type} (s : StackScanSym S) :
    decodeScanSym s.toToken = some s := by
  cases s <;> rfl

public theorem eq_toToken_of_decodeScanSym {S : Type} {tok : StackToken S} {s : StackScanSym S}
    (h : decodeScanSym tok = some s) : tok = s.toToken := by
  cases tok <;> simp [decodeScanSym] at h
  all_goals subst h; rfl

/-- Single-step transition relation of an NSA as the set of successor configurations. -/
@[reducible]
public def step (r₁ : conf M) : Set (conf M) :=
  match r₁.right with
  | [] => ∅
  | tok :: rightRest =>
      match decodeScanSym tok with
      | none => ∅
      | some scanSym =>
          { r₂ : conf M |
              (∃ act ∈ M.transitions r₁.state none scanSym,
                applyAction act r₁.input r₁.leftRev scanSym rightRest = some r₂) ∨
              (∃ a w', r₁.input = a :: w' ∧
                ∃ act ∈ M.transitions r₁.state (some a) scanSym,
                  applyAction act w' r₁.leftRev scanSym rightRest = some r₂) }

/-- One-step reachability between NSA configurations. -/
@[reducible]
public def Reaches₁ (r₁ r₂ : conf M) : Prop := r₂ ∈ step r₁

/-- Reflexive–transitive reachability between NSA configurations. -/
@[reducible]
public def Reaches : conf M → conf M → Prop := Relation.ReflTransGen Reaches₁

/-- Exact `n`-step reachability between NSA configurations. -/
public inductive ReachesIn : ℕ → conf M → conf M → Prop where
  | refl (r₁ : conf M) : ReachesIn 0 r₁ r₁
  | step {n : ℕ} {r₁ r₂ r₃ : conf M} :
      ReachesIn n r₁ r₂ → Reaches₁ r₂ r₃ → ReachesIn (n + 1) r₁ r₃

/-- Empty-stack acceptance (Aho 1969): input consumed and nested stack completely erased. -/
public def acceptsByEmptyStack (M : NSA Q T S) : Language T :=
  { w : List T | ∃ q : Q, Reaches (M.initConf w) ⟨q, [], [], []⟩ }

/-- Final-state acceptance: input consumed in a state belonging to `M.final_states`. -/
public def acceptsByFinalState (M : NSA Q T S) : Language T :=
  { w : List T | ∃ q ∈ M.final_states, ∃ l r : List (StackToken S),
      Reaches (M.initConf w) ⟨q, [], l, r⟩ }

/-! ### Basic Reachability Combinators -/

@[refl]
public theorem Reaches.refl (r₁ : conf M) : Reaches r₁ r₁ :=
  Relation.ReflTransGen.refl

public theorem Reaches.trans {r₁ r₂ r₃ : conf M} (h₁ : Reaches r₁ r₂) (h₂ : Reaches r₂ r₃) :
    Reaches r₁ r₃ :=
  Relation.ReflTransGen.trans h₁ h₂

public theorem Reaches.single {r₁ r₂ : conf M} (h : Reaches₁ r₁ r₂) : Reaches r₁ r₂ :=
  Relation.ReflTransGen.single h

public theorem reachesIn_zero {r₁ r₂ : conf M} (h : ReachesIn 0 r₁ r₂) : r₁ = r₂ := by
  cases h
  rfl

public theorem reaches₁_iff_reachesIn_one {r₁ r₂ : conf M} :
    Reaches₁ r₁ r₂ ↔ ReachesIn 1 r₁ r₂ := by
  constructor
  · exact ReachesIn.step (ReachesIn.refl r₁)
  · intro h
    rcases h with _ | ⟨h₀, h₁⟩
    obtain rfl := reachesIn_zero h₀
    exact h₁

public theorem reachesIn_one {r₁ r₂ : conf M} :
    ReachesIn 1 r₁ r₂ ↔ r₂ ∈ step r₁ :=
  reaches₁_iff_reachesIn_one.symm

public theorem reachesIn_iff_split_last {n : ℕ} {r₁ r₂ : conf M} :
    (∃ c : conf M, ReachesIn n r₁ c ∧ ReachesIn 1 c r₂) ↔ ReachesIn (n + 1) r₁ r₂ := by
  constructor
  · rintro ⟨c, h₁, h₂⟩
    exact ReachesIn.step h₁ (reaches₁_iff_reachesIn_one.mpr h₂)
  · intro h
    rcases h with _ | ⟨h₀, h₁⟩
    exact ⟨_, h₀, reaches₁_iff_reachesIn_one.mp h₁⟩

public theorem reachesIn_of_one_n {n : ℕ} {r₁ r₂ r₃ : conf M}
    (h₁ : ReachesIn 1 r₁ r₂) (h₂ : ReachesIn n r₂ r₃) :
    ReachesIn (n + 1) r₁ r₃ := by
  induction n generalizing r₃ with
  | zero =>
      obtain rfl := reachesIn_zero h₂
      exact h₁
  | succ n ih =>
      obtain ⟨c, hc₁, hc₂⟩ := reachesIn_iff_split_last.mpr h₂
      exact ReachesIn.step (ih hc₁) (reaches₁_iff_reachesIn_one.mpr hc₂)

public theorem reachesIn_iff_split_first {n : ℕ} {r₁ r₂ : conf M} :
    (∃ c : conf M, ReachesIn 1 r₁ c ∧ ReachesIn n c r₂) ↔ ReachesIn (n + 1) r₁ r₂ := by
  constructor
  · rintro ⟨c, h₁, h₂⟩
    exact reachesIn_of_one_n h₁ h₂
  · intro h
    induction n generalizing r₂ with
    | zero =>
        exact ⟨r₂, h, ReachesIn.refl r₂⟩
    | succ n ih =>
        rcases h with _ | @⟨_, _, c, _, h₁, h₂⟩
        obtain ⟨c₀, hc₀, hcn⟩ := ih h₁
        exact ⟨c₀, hc₀, ReachesIn.step hcn h₂⟩

public theorem reaches_iff_reachesIn {r₁ r₂ : conf M} :
    Reaches r₁ r₂ ↔ ∃ n : ℕ, ReachesIn n r₁ r₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ReachesIn.refl r₁⟩
    | tail _ h₂ ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, ReachesIn.step hn h₂⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl r => exact Relation.ReflTransGen.refl
    | step _ h₂ ih => exact ih.tail h₂

public theorem reaches_of_reachesIn {n : ℕ} {r₁ r₂ : conf M}
    (h : ReachesIn n r₁ r₂) : Reaches r₁ r₂ :=
  reaches_iff_reachesIn.mpr ⟨n, h⟩

public theorem not_reaches₁_empty_right {q : Q} {w : List T} {l : List (StackToken S)}
    {c : conf M} : ¬ Reaches₁ ⟨q, w, l, []⟩ c := by
  simp [Reaches₁, step]

public theorem reaches_empty_right {q : Q} {w : List T} {l : List (StackToken S)}
    {c : conf M} (h : Reaches ⟨q, w, l, []⟩ c) : c = ⟨q, w, l, []⟩ := by
  obtain ⟨n, hn⟩ := reaches_iff_reachesIn.mp h
  cases n with
  | zero => exact (reachesIn_zero hn).symm
  | succ n =>
      obtain ⟨c₁, hc₁, _⟩ := reachesIn_iff_split_first.mpr hn
      exact False.elim (not_reaches₁_empty_right (reaches₁_iff_reachesIn_one.mpr hc₁))

/-! ### Input Monotonicity & Unconsumed Input -/

public theorem applyAction_input {act : NSAAction Q S} {w' : List T}
    {l : List (StackToken S)} {s : StackScanSym S} {r : List (StackToken S)} {c : conf M}
    (h : applyAction act w' l s r = some c) : c.input = w' := by
  cases act with
  | pushdown next push =>
      cases l with
      | nil => simp [applyAction] at h
      | cons hd tl =>
          cases hd <;> cases s <;> simp [applyAction] at h
          subst h; rfl
  | readMove next dir =>
      cases dir with
      | stay => simp [applyAction] at h; subst h; rfl
      | down =>
          cases r with
          | nil => simp [applyAction] at h
          | cons hd tl => simp [applyAction] at h; subst h; rfl
      | up =>
          cases l with
          | nil => simp [applyAction] at h
          | cons hd tl =>
              cases hd <;> simp [applyAction] at h
              all_goals subst h; rfl
  | createStack next init =>
      cases s <;> simp [applyAction] at h
      subst h; rfl
  | destroyStack next =>
      cases l with
      | nil => simp [applyAction] at h
      | cons hd tl =>
          cases hd <;> cases s <;> simp [applyAction] at h
          subst h
          cases tl <;> rfl

public theorem applyAction_appendInput {act : NSAAction Q S} {w' : List T} (x : List T)
    {l : List (StackToken S)} {s : StackScanSym S} {r : List (StackToken S)} {c : conf M} :
    applyAction (M := M) act w' l s r = some c ↔
      applyAction (M := M) act (w' ++ x) l s r = some (c.appendInput x) := by
  rcases c with ⟨q₂, w₂, l₂, r₂⟩
  cases act with
  | pushdown next push =>
      cases l with
      | nil => simp [applyAction]
      | cons hd tl =>
          cases hd <;> cases s <;> simp [applyAction, conf.appendInput]
  | readMove next dir =>
      cases dir with
      | stay => simp [applyAction, conf.appendInput]
      | down =>
          cases r <;> simp [applyAction, conf.appendInput]
      | up =>
          cases l with
          | nil => simp [applyAction]
          | cons hd tl => cases hd <;> simp [applyAction, conf.appendInput]
  | createStack next init =>
      cases s <;> simp [applyAction, conf.appendInput]
  | destroyStack next =>
      cases l with
      | nil => simp [applyAction]
      | cons hd tl =>
          cases hd <;> cases s <;> simp [applyAction]
          cases tl <;> simp [afterDestroy, conf.appendInput]

/-- Characterize a single step by the optional input symbol `a? : Option T` consumed. -/
public def optToList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

public theorem reaches₁_iff_exists_action {r₁ r₂ : conf M} :
    Reaches₁ r₁ r₂ ↔
      ∃ (scanSym : StackScanSym S) (rightRest : List (StackToken S))
        (a? : Option T) (w' : List T) (act : NSAAction Q S),
        r₁.right = scanSym.toToken :: rightRest ∧
        r₁.input = optToList a? ++ w' ∧
        act ∈ M.transitions r₁.state a? scanSym ∧
        applyAction act w' r₁.leftRev scanSym rightRest = some r₂ := by
  constructor
  · intro h
    unfold Reaches₁ step at h
    rcases hr : r₁.right with _ | ⟨tok, rightRest⟩
    · rw [hr] at h; exact False.elim h
    · rw [hr] at h
      dsimp only at h
      rcases hd : decodeScanSym tok with _ | scanSym
      · rw [hd] at h; exact False.elim h
      · rw [hd] at h
        have htok := eq_toToken_of_decodeScanSym hd
        rcases h with ⟨act, htr, happ⟩ | ⟨a, w', hinp, act, htr, happ⟩
        · exact ⟨scanSym, rightRest, none, r₁.input, act, by rw [htok], rfl, htr, happ⟩
        · exact ⟨scanSym, rightRest, some a, w', act, by rw [htok], hinp, htr, happ⟩
  · rintro ⟨scanSym, rightRest, a?, w', act, hr, hinp, htr, happ⟩
    unfold Reaches₁ step
    rw [hr]
    dsimp only
    rw [decodeScanSym_toToken]
    cases a? with
    | none =>
        left
        simp only [optToList, List.nil_append] at hinp
        rw [hinp]
        exact ⟨act, htr, happ⟩
    | some a =>
        right
        exact ⟨a, w', hinp, act, htr, happ⟩

public theorem decreasing_input_one {r₁ r₂ : conf M} (h : Reaches₁ r₁ r₂) :
    ∃ u : List T, r₁.input = u ++ r₂.input := by
  obtain ⟨_, _, a?, w', _, _, hinp, _, happ⟩ := reaches₁_iff_exists_action.mp h
  rw [applyAction_input happ]
  exact ⟨optToList a?, hinp⟩

public theorem decreasing_input {r₁ r₂ : conf M} (h : Reaches r₁ r₂) :
    ∃ u : List T, r₁.input = u ++ r₂.input := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
      obtain ⟨u₁, hu₁⟩ := ih
      obtain ⟨u₂, hu₂⟩ := decreasing_input_one hstep
      exact ⟨u₁ ++ u₂, by simp [hu₁, hu₂]⟩

public theorem unconsumed_input_one {r₁ r₂ : conf M} (x : List T) :
    Reaches₁ r₁ r₂ ↔ Reaches₁ (r₁.appendInput x) (r₂.appendInput x) := by
  rw [reaches₁_iff_exists_action, reaches₁_iff_exists_action]
  constructor
  · rintro ⟨scanSym, rightRest, a?, w', act, hr, hinp, htr, happ⟩
    refine ⟨scanSym, rightRest, a?, w' ++ x, act, hr, ?_, htr,
      (applyAction_appendInput x).mp happ⟩
    simp [hinp, List.append_assoc]
  · rintro ⟨scanSym, rightRest, a?, w_ext, act, hr, hinp, htr, happ⟩
    have hw_eq : (r₂.appendInput x).input = w_ext := applyAction_input happ
    dsimp only [conf.appendInput] at hw_eq hinp
    subst w_ext
    refine ⟨scanSym, rightRest, a?, r₂.input, act, hr, ?_, htr,
      (applyAction_appendInput x).mpr happ⟩
    simpa [← List.append_assoc] using hinp

public theorem unconsumed_input_N {n : ℕ} {r₁ r₂ : conf M} (x : List T) :
    ReachesIn n r₁ r₂ ↔ ReachesIn n (r₁.appendInput x) (r₂.appendInput x) := by
  constructor
  · intro h
    induction h with
    | refl c => exact ReachesIn.refl (c.appendInput x)
    | step _ hstep ih =>
        exact ReachesIn.step ih ((unconsumed_input_one x).mp hstep)
  · intro h
    induction n generalizing r₁ r₂ with
    | zero =>
        have heq := reachesIn_zero h
        simp only [conf.appendInput, conf.mk.injEq, List.append_cancel_right_eq] at heq
        rcases r₁ with ⟨q₁, w₁, l₁, rt₁⟩
        rcases r₂ with ⟨q₂, w₂, l₂, rt₂⟩
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        exact ReachesIn.refl _
    | succ n ih =>
        obtain ⟨c, hc₁, hc₂⟩ := reachesIn_iff_split_last.mpr h
        have hc₂' := reaches₁_iff_reachesIn_one.mpr hc₂
        obtain ⟨u, hu⟩ := decreasing_input_one hc₂'
        let c' : conf M := ⟨c.state, u ++ r₂.input, c.leftRev, c.right⟩
        have hc_eq : c'.appendInput x = c := by
          rcases c with ⟨qc, wc, lc, rc⟩
          simp only [c', conf.appendInput, conf.mk.injEq, true_and, and_true]
          simpa [List.append_assoc] using hu.symm
        rw [← hc_eq] at hc₁ hc₂'
        exact ReachesIn.step (ih hc₁) ((unconsumed_input_one x).mpr hc₂')

public theorem unconsumed_input {r₁ r₂ : conf M} (x : List T) :
    Reaches r₁ r₂ ↔ Reaches (r₁.appendInput x) (r₂.appendInput x) := by
  rw [reaches_iff_reachesIn, reaches_iff_reachesIn]
  exact ⟨fun ⟨n, h⟩ => ⟨n, (unconsumed_input_N x).mp h⟩,
    fun ⟨n, h⟩ => ⟨n, (unconsumed_input_N x).mpr h⟩⟩

/-! ### Structural Tape Invariants (Aho 1969, §2)

Every non-empty configuration reachable from `M.initConf w` satisfies:
1. `topMarker` never occurs in `right`.
2. `right` is non-empty and its last token is `botMarker`.
3. `leftRev` is non-empty and its last token (the leftmost token on the tape) is `topMarker`.
4. Every `topMarker` in `leftRev` except the last one is immediately followed in `leftRev`
   by `sym Z` (meaning in left-to-right tape order, every inner `$` is immediately preceded
   by its creator symbol `sym Z`).
5. The total number of `topMarker`s in `leftRev` equals the total number of `botMarker`s in
   `leftRev ++ right`. -/

/-- No `topMarker` occurs in `xs`. -/
public def NoTop {S : Type} (xs : List (StackToken S)) : Prop :=
  ∀ t ∈ xs, t ≠ StackToken.topMarker

/-- Boolean test for `topMarker`. -/
public def isTop {S : Type} : StackToken S → Bool
  | .topMarker => true
  | _ => false

/-- Boolean test for `botMarker`. -/
public def isBot {S : Type} : StackToken S → Bool
  | .botMarker => true
  | _ => false

/-- Count occurrences of `topMarker` in `xs`. -/
public def countTop {S : Type} (xs : List (StackToken S)) : ℕ :=
  xs.countP isTop

/-- Count occurrences of `botMarker` in `xs`. -/
public def countBot {S : Type} (xs : List (StackToken S)) : ℕ :=
  xs.countP isBot

@[simp]
public theorem countTop_nil {S : Type} : countTop ([] : List (StackToken S)) = 0 := rfl

@[simp]
public theorem countBot_nil {S : Type} : countBot ([] : List (StackToken S)) = 0 := rfl

@[simp]
public theorem countTop_cons {S : Type} (t : StackToken S) (xs : List (StackToken S)) :
    countTop (t :: xs) = (if isTop t then 1 else 0) + countTop xs := by
  simp [countTop, List.countP_cons, Nat.add_comm]

@[simp]
public theorem countBot_cons {S : Type} (t : StackToken S) (xs : List (StackToken S)) :
    countBot (t :: xs) = (if isBot t then 1 else 0) + countBot xs := by
  simp [countBot, List.countP_cons, Nat.add_comm]

@[simp]
public theorem countBot_append {S : Type} (xs ys : List (StackToken S)) :
    countBot (xs ++ ys) = countBot xs + countBot ys := by
  simp [countBot, List.countP_append]

@[simp]
public theorem countBot_map_sym {S : Type} (xs : List S) :
    countBot (xs.map StackToken.sym) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [isBot, ih]

@[simp]
public theorem isTop_toToken {S : Type} (s : StackScanSym S) :
    isTop s.toToken = false := by
  cases s <;> rfl

public theorem NoTop.map_sym {S : Type} (xs : List S) : NoTop (xs.map StackToken.sym) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  simp

/-- Structural invariant on `leftRev`: non-empty, ends with `[.topMarker]`, and every earlier
`.topMarker` in `leftRev` is immediately followed by `.sym Z` (its creator cell), where the
creator's prefix `l` had strictly fewer `botMarker`s than `topMarker`s. -/
public inductive LeftWF {S : Type} : List (StackToken S) → Prop where
  | outer : LeftWF [.topMarker]
  | cons_nonTop {tok : StackToken S} {l : List (StackToken S)} :
      tok ≠ .topMarker → LeftWF l → LeftWF (tok :: l)
  | cons_created {Z : S} {l : List (StackToken S)} :
      countBot l < countTop l → LeftWF l → LeftWF (.topMarker :: .sym Z :: l)

public theorem LeftWF.ne_nil {S : Type} {l : List (StackToken S)} (h : LeftWF l) : l ≠ [] := by
  cases h <;> simp

public theorem LeftWF.countTop_pos {S : Type} {l : List (StackToken S)} (h : LeftWF l) :
    0 < countTop l := by
  induction h with
  | outer => simp [isTop]
  | @cons_nonTop tok _ hne _ ih =>
      cases tok <;> simp [isTop] at hne ⊢ <;> omega
  | cons_created _ _ ih => simp [isTop]; omega

public theorem LeftWF.single_top_of_countTop_eq_one {S : Type} {l : List (StackToken S)}
    (h : LeftWF l) (hc : countTop l = 1) :
    ∀ l', l = .topMarker :: l' → l' = [] := by
  induction h with
  | outer =>
      intro l' hl'
      simpa using hl'
  | cons_nonTop hne _ _ =>
      intro l' hl'
      cases hl'
      exact False.elim (hne rfl)
  | cons_created _ hsub _ =>
      intro l' _
      have hpos := hsub.countTop_pos
      simp [isTop] at hc
      omega

/-- Structural well-formedness of an NSA tape `(leftRev, right)`: either completely empty
`([], [])`, or a well-formed nested-stack zipper. -/
public def TapeWF {S : Type} (leftRev right : List (StackToken S)) : Prop :=
  (leftRev = [] ∧ right = []) ∨
    (LeftWF leftRev ∧ NoTop right ∧ right.getLast? = some .botMarker ∧
      countTop leftRev = countBot leftRev + countBot right)

public theorem initConf_tapeWF (M : NSA Q T S) (w : List T) :
    TapeWF (M.initConf w).leftRev (M.initConf w).right := by
  right
  refine ⟨LeftWF.outer, ?_, rfl, by simp [initConf, isTop, isBot]⟩
  intro t ht
  simp [initConf] at ht
  rcases ht with rfl | rfl <;> simp

private theorem getLast?_append_of_ne_nil {α : Type} (xs : List α) {ys : List α}
    (hys : ys ≠ []) : (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hne : xs ++ ys ≠ [] := List.append_ne_nil_of_right_ne_nil xs hys
      rw [List.cons_append, List.getLast?_cons_of_ne_nil hne, ih]

private theorem countBot_pos_of_getLast?_bot {S : Type} {r : List (StackToken S)}
    (h : r.getLast? = some .botMarker) : 0 < countBot r := by
  induction r with
  | nil => simp at h
  | cons hd tl ih =>
      cases tl with
      | nil =>
          simp at h
          subst hd
          simp [isBot]
      | cons b tl' =>
          rw [List.getLast?_cons_cons] at h
          have hpos := ih h
          rw [countBot_cons]
          omega

/-- Every single-step transition of an NSA preserves `TapeWF`. -/
public theorem step_preserves_tapeWF {r₁ r₂ : conf M}
    (hwf : TapeWF r₁.leftRev r₁.right) (hstep : Reaches₁ r₁ r₂) :
    TapeWF r₂.leftRev r₂.right := by
  obtain ⟨scanSym, rightRest, a?, w', act, hright, _, _, happ⟩ :=
    reaches₁_iff_exists_action.mp hstep
  rcases hwf with ⟨_, hr_nil⟩ | ⟨hlwf, hnotop, hlast, hcount⟩
  · rw [hr_nil] at hright; cases hright
  · rw [hright] at hnotop hlast hcount
    have hnotop_rest : NoTop rightRest := fun t ht => hnotop t (List.mem_cons_of_mem _ ht)
    cases act with
    | pushdown next push =>
        cases hlr : r₁.leftRev with
        | nil => rw [hlr] at happ; simp [applyAction] at happ
        | cons hd leftRest =>
            rw [hlr] at happ
            cases hd <;> cases scanSym <;> simp [applyAction] at happ
            subst happ
            have hrest_ne : rightRest ≠ [] := by
              intro hnil
              rw [hnil] at hlast
              simp [StackScanSym.toToken] at hlast
            have hlast_rest : rightRest.getLast? = some .botMarker := by
              rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hlast
            right
            refine ⟨hlr ▸ hlwf, ?_, getLast?_append_of_ne_nil _ hrest_ne ▸ hlast_rest, ?_⟩
            · intro t ht
              rcases List.mem_append.mp ht with h1 | h2
              · exact NoTop.map_sym push t h1
              · exact hnotop_rest t h2
            · rw [← hlr]
              simpa [StackScanSym.toToken, isBot] using hcount
    | readMove next dir =>
        cases dir with
        | stay =>
            simp [applyAction] at happ
            subst happ
            exact Or.inr ⟨hlwf, hnotop, hlast, hcount⟩
        | down =>
            cases hrr : rightRest with
            | nil => rw [hrr] at happ; simp [applyAction] at happ
            | cons nextTok r'' =>
                rw [hrr] at happ
                simp [applyAction] at happ
                subst happ
                right
                refine ⟨LeftWF.cons_nonTop scanSym.toToken_ne_topMarker hlwf, hrr ▸ hnotop_rest,
                  ?_, ?_⟩
                · simpa [hrr] using hlast
                · simp [hrr] at hcount ⊢
                  omega
        | up =>
            cases hlr : r₁.leftRev with
            | nil => rw [hlr] at happ; simp [applyAction] at happ
            | cons prev leftRest =>
                rw [hlr] at happ hlwf hcount
                cases prev with
                | topMarker => simp [applyAction] at happ
                | sym Z =>
                    simp [applyAction] at happ
                    subst happ
                    cases hlwf with
                    | cons_nonTop _ hsub =>
                        right
                        refine ⟨hsub, ?_, ?_, ?_⟩
                        · intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht
                          · simp
                          · exact hnotop t ht
                        · rw [List.getLast?_cons_of_ne_nil (by simp)]
                          exact hlast
                        · simpa [isTop, isBot] using hcount
                | botMarker =>
                    simp [applyAction] at happ
                    subst happ
                    cases hlwf with
                    | cons_nonTop _ hsub =>
                        right
                        refine ⟨hsub, ?_, ?_, ?_⟩
                        · intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht
                          · simp
                          · exact hnotop t ht
                        · rw [List.getLast?_cons_of_ne_nil (by simp)]
                          exact hlast
                        · simp [isTop, isBot] at hcount ⊢
                          omega
    | createStack next init =>
        cases scanSym with
        | botMarker => simp [applyAction] at happ
        | sym Z =>
            simp [applyAction] at happ
            subst happ
            have hrest_ne : rightRest ≠ [] := by
              intro hnil
              rw [hnil] at hlast
              simp [StackScanSym.toToken] at hlast
            have hlast_rest : rightRest.getLast? = some .botMarker := by
              rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hlast
            have hbot_pos : 0 < countBot rightRest := countBot_pos_of_getLast?_bot hlast_rest
            have hlt : countBot r₁.leftRev < countTop r₁.leftRev := by
              simp [StackScanSym.toToken, isBot] at hcount
              omega
            right
            refine ⟨LeftWF.cons_created hlt hlwf, ?_, ?_, ?_⟩
            · intro t ht
              rcases List.mem_append.mp ht with h1 | h2
              · exact NoTop.map_sym init t h1
              · simp at h2
                rcases h2 with rfl | h2
                · simp
                · exact hnotop_rest t h2
            · rw [getLast?_append_of_ne_nil _ (by simp),
                List.getLast?_cons_of_ne_nil hrest_ne]
              exact hlast_rest
            · simp [StackScanSym.toToken, isTop, isBot] at hcount ⊢
              omega
    | destroyStack next =>
        cases hlr : r₁.leftRev with
        | nil => rw [hlr] at happ; simp [applyAction] at happ
        | cons hd leftRest =>
            rw [hlr] at happ hlwf hcount
            cases hd <;> cases scanSym <;> simp [applyAction] at happ
            subst happ
            cases hlwf with
            | outer =>
                simp [afterDestroy]
                left
                refine ⟨rfl, ?_⟩
                by_contra hrr_ne
                have hlast_rest : rightRest.getLast? = some .botMarker := by
                  rwa [List.getLast?_cons_of_ne_nil hrr_ne] at hlast
                have hpos := countBot_pos_of_getLast?_bot hlast_rest
                simp [StackScanSym.toToken, isTop, isBot] at hcount
                omega
            | cons_nonTop hne _ =>
                exact False.elim (hne rfl)
            | @cons_created Z l'' hlt hsub =>
                simp [afterDestroy]
                have hrr_ne : rightRest ≠ [] := by
                  intro hnil
                  rw [hnil] at hcount
                  simp [StackScanSym.toToken, isTop, isBot] at hcount
                  omega
                have hlast_rest : rightRest.getLast? = some .botMarker := by
                  rwa [List.getLast?_cons_of_ne_nil hrr_ne] at hlast
                right
                refine ⟨hsub, ?_, ?_, ?_⟩
                · intro t ht
                  simp at ht
                  rcases ht with rfl | ht
                  · simp
                  · exact hnotop_rest t ht
                · rw [List.getLast?_cons_of_ne_nil hrr_ne]
                  exact hlast_rest
                · simp [StackScanSym.toToken, isTop, isBot] at hcount ⊢
                  omega

/-- Every multi-step run of an NSA preserves `TapeWF`. -/
public theorem reaches_preserves_tapeWF {r₁ r₂ : conf M}
    (hwf : TapeWF r₁.leftRev r₁.right) (h : Reaches r₁ r₂) :
    TapeWF r₂.leftRev r₂.right := by
  induction h with
  | refl => exact hwf
  | tail _ hstep ih => exact step_preserves_tapeWF ih hstep

/-- Every configuration reachable from `M.initConf w` satisfies `TapeWF`. -/
public theorem initConf_reaches_tapeWF {w : List T} {c : conf M}
    (h : Reaches (M.initConf w) c) : TapeWF c.leftRev c.right :=
  reaches_preserves_tapeWF (M.initConf_tapeWF w) h

/-! ### Language Recognition Predicates & Classes -/

variable {T : Type} [Fintype T]

/-- A language over a finite terminal alphabet is accepted by some NSA via empty-stack
acceptance. -/
public def is_NSA_emptyStack (L : Language T) : Prop :=
  ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S), ∃ M : NSA Q T S, M.acceptsByEmptyStack = L

/-- A language over a finite terminal alphabet is accepted by some NSA (via empty-stack
acceptance, following Aho 1969). -/
public abbrev is_NSA (L : Language T) : Prop := is_NSA_emptyStack L

@[simp]
public theorem is_NSA_emptyStack_iff_is_NSA {L : Language T} :
    is_NSA_emptyStack L ↔ is_NSA L := Iff.rfl

/-- A language over a finite terminal alphabet is accepted by some NSA via final-state
acceptance. -/
public def is_NSA_finalState (L : Language T) : Prop :=
  ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S), ∃ M : NSA Q T S, M.acceptsByFinalState = L

/-- The class of languages recognized by NSAs via empty-stack acceptance. -/
public def EmptyStackClass : Set (Language T) :=
  Set.ofPred is_NSA

/-- The class of NSA-recognizable languages (`NSA.Class`). -/
public alias Class := NSA.EmptyStackClass

/-- The class of languages recognized by NSAs via final-state acceptance. -/
public def FinalStateClass : Set (Language T) :=
  Set.ofPred is_NSA_finalState

end NSA

export NSA (is_NSA_emptyStack is_NSA is_NSA_emptyStack_iff_is_NSA is_NSA_finalState)
