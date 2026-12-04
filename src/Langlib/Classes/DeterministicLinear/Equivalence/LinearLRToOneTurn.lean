module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.DeterministicLinear.Definition
public import Langlib.Automata.DeterministicFiniteTurn.Closure
import Langlib.Grammars.LR.Equivalence.MachineCorrectness

@[expose]
public section

/-! # Deterministic Linear Grammars Compile to `1`-Turn DPDAs

In a linear grammar `G`, every production right-hand side contains at most one nonterminal, so
every sentential form reachable in `G.augment` contains at most one nonterminal. When the canonical
LR(`k`) parser runs on an input word:
1. **Phase `0` (upstroke)**: before the first reduction, the viable prefix contains terminals only
   and every shift pushes one canonical kernel onto the stack (`1 ≤ |β|`).
2. **Phase `1` (downstroke)**: the first reduction (which uses a terminal-only base rule) transitions
   to Phase `1`. Thereafter, the viable prefix has the form `u ++ [nonterminal A] ++ v` where `|v|`
   is bounded by the maximum right-hand side length `maxRhsLen G`. By storing the `|v| + 1` kernels
   for `[nonterminal A] ++ v` in **finite control** (`TopFrames G k`) while keeping only `u`'s
   kernels on the DPDA stack:
   - terminal shifts update `TopFrames` in finite control without changing stack height (`|β| = 1`);
   - reductions `B → u_r A v_r` clear `TopFrames` in finite control, pop `|u_r|` kernels from the
     DPDA stack (`|β| = 0`), and record `goto(top, B)` in `TopFrames` (`|β| = 1`).

Thus the marked parser DPDA syntactically makes at most `1` turn on every run (`HasPhaseWitness`),
and endmarker removal (`is_kTurnDPDA_of_marked_machine`) yields a `1`-turn DPDA over `T`.
-/

open Language PDA Relation
open CF_grammar.LRk
open CF_grammar.LRk.CanonicalParser

namespace DeterministicLinear.LRToOneTurn

variable {T : Type} [Fintype T]

/-! ## Linear Sentential Form Helpers -/

omit [Fintype T] in
private theorem augment_linear_of_isLinear {G : CF_grammar T} (hLin : G.IsLinear) :
    G.augment.IsLinear := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hmapped
  · exact Or.inr ⟨[], some G.initial, [], rfl⟩
  · rcases List.mem_map.mp hmapped with ⟨r₀, hr₀, rfl⟩
    rcases hLin r₀ hr₀ with hterm | ⟨u, B, v, hrhs⟩
    · left
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      rcases hterm s hs with ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · right
      refine ⟨u, some B, v, ?_⟩
      simp [CF_grammar.augmentRule, hrhs, CF_grammar.augmentString_append,
        CF_grammar.augmentString_map_terminal]
      rfl

private def countNonterminals {A N : Type} (s : List (symbol A N)) : ℕ :=
  (s.filter fun x => match x with | .nonterminal _ => true | .terminal _ => false).length

private theorem countNonterminals_append {A N : Type} (s₁ s₂ : List (symbol A N)) :
    countNonterminals (s₁ ++ s₂) = countNonterminals s₁ + countNonterminals s₂ := by
  simp [countNonterminals, List.filter_append]

private theorem countNonterminals_map_terminal {A N : Type} (w : List A) :
    countNonterminals (w.map (symbol.terminal (N := N))) = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem countNonterminals_nonterminal {A N : Type} (X : N) :
    countNonterminals ([symbol.nonterminal X] : List (symbol A N)) = 1 := rfl

private theorem eq_map_terminal_of_countNonterminals_zero {A N : Type}
    {s : List (symbol A N)} (h : countNonterminals s = 0) :
    ∃ w : List A, s = w.map symbol.terminal := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      cases x with
      | terminal t =>
          obtain ⟨w, hw⟩ := ih h
          exact ⟨t :: w, congrArg (List.cons (symbol.terminal t)) hw⟩
      | nonterminal _ =>
          simp [countNonterminals] at h

omit [Fintype T] in
private theorem linear_output_countNonterminals_le_one {N : Type} {s : List (symbol T N)}
    (h : linear_output s) : countNonterminals s ≤ 1 := by
  rcases h with hterm | ⟨u, B, v, rfl⟩
  · have hzero : countNonterminals s = 0 := by
      induction s with
      | nil => rfl
      | cons x xs ih =>
          rcases hterm x List.mem_cons_self with ⟨t, rfl⟩
          exact ih fun y hy => hterm y (List.mem_cons_of_mem _ hy)
    omega
  · simp only [countNonterminals_append, countNonterminals_nonterminal,
      countNonterminals_map_terminal]
    omega

omit [Fintype T] in
private theorem derivesRightmost_countNonterminals_le_one {H : CF_grammar T} (hLin : H.IsLinear)
    {s : List (symbol T H.nt)}
    (h : H.DerivesRightmost [symbol.nonterminal H.initial] s) :
    countNonterminals s ≤ 1 := by
  induction h with
  | refl => simp [countNonterminals]
  | @tail u v _ hstep ih =>
      rcases hstep with ⟨r, hr, p, la, rfl, rfl⟩
      simp only [countNonterminals_append, countNonterminals_nonterminal,
        countNonterminals_map_terminal] at ih ⊢
      have hrCount := linear_output_countNonterminals_le_one (hLin r hr)
      omega

omit [Fintype T] in
private theorem prehandle_prefix_map_terminal {G : CF_grammar T} (hLin : G.IsLinear)
    {p : List (symbol T G.augment.nt)} {A : G.augment.nt} {s : List T}
    (h : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (p ++ [symbol.nonterminal A] ++ s.map symbol.terminal)) :
    ∃ u : List T, p = u.map symbol.terminal := by
  have hle := derivesRightmost_countNonterminals_le_one (augment_linear_of_isLinear hLin) h
  simp only [countNonterminals_append, countNonterminals_nonterminal,
    countNonterminals_map_terminal] at hle
  exact eq_map_terminal_of_countNonterminals_zero (by omega)

omit [Fintype T] in
private theorem map_terminal_nonterminal_split_unique {N : Type}
    {u₁ v₁ u₂ v₂ : List T} {A B : N}
    (h : u₁.map (symbol.terminal (N := N)) ++ [symbol.nonterminal A] ++ v₁.map symbol.terminal =
      u₂.map symbol.terminal ++ [symbol.nonterminal B] ++ v₂.map symbol.terminal) :
    u₁ = u₂ ∧ A = B ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
      cases u₂ with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
            symbol.nonterminal.injEq] at h
          refine ⟨rfl, h.1, ?_⟩
          exact List.map_injective_iff.mpr (fun _ _ heq => symbol.terminal.inj heq) h.2
      | cons b u₂ =>
          simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
            List.cons.injEq] at h
          cases h.1
  | cons a u₁ ih =>
      cases u₂ with
      | nil =>
          simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append,
            List.cons.injEq] at h
          cases h.1
      | cons b u₂ =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq,
            symbol.terminal.injEq] at h
          obtain ⟨rfl, htail⟩ := h
          obtain ⟨hu, hAB, hv⟩ := ih htail
          exact ⟨congrArg (List.cons a) hu, hAB, hv⟩

/-! ## Bounded Top-of-Stack Frames in Finite Control -/

/-- Maximum right-hand side length among all productions of `G.augment`. -/
public def maxRhsLen (G : CF_grammar T) : ℕ :=
  (G.augment.rules.map fun r => r.2.length).foldr max 0

omit [Fintype T] in
public theorem rhs_length_le_maxRhsLen (G : CF_grammar T)
    {r : G.augment.nt × List (symbol T G.augment.nt)} (hr : r ∈ G.augment.rules) :
    r.2.length ≤ maxRhsLen G := by
  unfold maxRhsLen
  have hmem : r.2.length ∈ G.augment.rules.map fun r => r.2.length :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  generalize G.augment.rules.map (fun r => r.2.length) = ls at hmem ⊢
  clear hr
  induction ls with
  | nil => simp at hmem
  | cons n ns ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with hhead | hns
      · rw [hhead]
        exact Nat.le_max_left n _
      · exact le_trans (ih hns) (Nat.le_max_right n _)

noncomputable section

/-- Nonempty bounded sequence of `1` to `maxRhsLen G + 1` canonical kernels, stored top-first in
finite control during Phase `1`. -/
public abbrev TopFrames (G : CF_grammar T) (k : ℕ) :=
  Σ m : Fin (maxRhsLen G + 1), Fin (m.val + 1) → KernelState G k

public noncomputable instance instFintypeTopFrames (G : CF_grammar T) (k : ℕ) :
    Fintype (TopFrames G k) := by
  classical
  exact Sigma.instFintype

public def TopFrames.len {G : CF_grammar T} {k : ℕ} (tf : TopFrames G k) : ℕ :=
  tf.1.val + 1

public def TopFrames.head {G : CF_grammar T} {k : ℕ} (tf : TopFrames G k) : KernelState G k :=
  tf.2 ⟨0, Nat.zero_lt_succ _⟩

public def TopFrames.toList {G : CF_grammar T} {k : ℕ} (tf : TopFrames G k) :
    List (KernelState G k) :=
  List.ofFn tf.2

public def TopFrames.singleton (G : CF_grammar T) (k : ℕ) (q : KernelState G k) : TopFrames G k :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, fun _ => q⟩

public def TopFrames.push {G : CF_grammar T} {k : ℕ} (q : KernelState G k)
    (tf : TopFrames G k) (h : tf.1.val + 1 < maxRhsLen G + 1) : TopFrames G k :=
  ⟨⟨tf.1.val + 1, h⟩, Fin.cons q tf.2⟩

@[simp]
private theorem TopFrames.len_singleton (G : CF_grammar T) (k : ℕ) (q : KernelState G k) :
    (TopFrames.singleton G k q).len = 1 := rfl

@[simp]
private theorem TopFrames.head_singleton (G : CF_grammar T) (k : ℕ) (q : KernelState G k) :
    (TopFrames.singleton G k q).head = q := rfl

@[simp]
private theorem TopFrames.toList_singleton (G : CF_grammar T) (k : ℕ) (q : KernelState G k) :
    (TopFrames.singleton G k q).toList = [q] := rfl

@[simp]
private theorem TopFrames.len_push {G : CF_grammar T} {k : ℕ} (q : KernelState G k)
    (tf : TopFrames G k) (h : tf.1.val + 1 < maxRhsLen G + 1) :
    (tf.push q h).len = tf.len + 1 := rfl

@[simp]
private theorem TopFrames.head_push {G : CF_grammar T} {k : ℕ} (q : KernelState G k)
    (tf : TopFrames G k) (h : tf.1.val + 1 < maxRhsLen G + 1) :
    (tf.push q h).head = q := rfl

@[simp]
private theorem TopFrames.toList_push {G : CF_grammar T} {k : ℕ} (q : KernelState G k)
    (tf : TopFrames G k) (h : tf.1.val + 1 < maxRhsLen G + 1) :
    (tf.push q h).toList = q :: tf.toList := by
  simp [TopFrames.toList, TopFrames.push, List.ofFn_succ]

@[simp]
private theorem TopFrames.length_toList {G : CF_grammar T} {k : ℕ} (tf : TopFrames G k) :
    tf.toList.length = tf.len := by
  simp [TopFrames.toList, TopFrames.len]

private theorem TopFrames.toList_eq_head_cons {G : CF_grammar T} {k : ℕ} (tf : TopFrames G k) :
    ∃ tail, tf.toList = tf.head :: tail :=
  ⟨List.ofFn (fun i : Fin tf.1.val => tf.2 i.succ),
    by simp [TopFrames.toList, TopFrames.head, List.ofFn_succ]⟩

/-! ## Concrete `1`-Turn Marked Linear LR(`k`) Machine -/

public inductive LinControl (G : CF_grammar T) (k : ℕ) where
  | load (count : Fin (k + 1)) (buffer : Lookahead T k)
  | parse0 (kernel : KernelState G k) (buffer : Lookahead T k)
  | refill0 (kernel : KernelState G k) (buffer : Lookahead T k)
  | pop (cursor : Buffered.ReductionCursor G) (buffer : Lookahead T k)
  | parse1 (frames : TopFrames G k) (buffer : Lookahead T k)
  | refill1 (frames : TopFrames G k) (buffer : Lookahead T k)
  | accept
  | reject
deriving Fintype

public def linInitialControl (G : CF_grammar T) (k : ℕ) : LinControl G k :=
  .load ⟨0, Nat.zero_lt_succ k⟩ (eofLookahead T k)

public def linInputTransition (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (q : LinControl G k) (x : Option T) (Z : Buffered.StackSymbol G k) :
    Option (LinControl G k × List (Buffered.StackSymbol G k)) := by
  classical
  exact match q with
  | .load count buffer =>
      if hc : count.val < k then
        match x with
        | none =>
            some (.parse0 (startKernel G k) (Buffered.finishBuffer buffer count.val), [Z])
        | some a =>
            let buffer' := Buffered.setBuffer buffer count.val (some a)
            if count.val + 1 = k then
              some (.parse0 (startKernel G k) buffer', [Z])
            else
              some (.load ⟨count.val + 1, by omega⟩ buffer', [Z])
      else none
  | .refill0 kernel buffer =>
      some (.parse0 kernel (Buffered.shiftBuffer hk buffer x), [Z])
  | .refill1 frames buffer =>
      some (.parse1 frames (Buffered.shiftBuffer hk buffer x), [Z])
  | _ => none

public def linEpsilonTransition (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (q : LinControl G k) (Z : Buffered.StackSymbol G k) :
    Option (LinControl G k × List (Buffered.StackSymbol G k)) := by
  classical
  exact match q with
  | .parse0 kernel buffer =>
      match tableAction G k kernel buffer with
      | .accept => some (.accept, [Z])
      | .error => some (.reject, [Z])
      | .reduce r => some (.pop (Buffered.fullCursor G r) buffer, [Z])
      | .shift =>
          match lookaheadHead k buffer with
          | none => some (.reject, [Z])
          | some a =>
              let next := nextKernel G k kernel (symbol.terminal a)
              if Buffered.lastBuffer hk buffer = none then
                some (.parse0 next (Buffered.shiftBuffer hk buffer none), some next :: [Z])
              else
                some (.refill0 next buffer, some next :: [Z])
  | .pop cursor buffer =>
      if h : 0 < cursor.remaining then
        match Z with
        | none => some (.reject, [Z])
        | some _ => some (.pop (cursor.pred h) buffer, [])
      else
        let previous := Buffered.kernelOfTop G k Z
        let rule := ruleAt G.augment cursor.rule
        let next := nextKernel G k previous (symbol.nonterminal rule.1)
        some (.parse1 (TopFrames.singleton G k next) buffer, [Z])
  | .parse1 frames buffer =>
      let kernel := frames.head
      match tableAction G k kernel buffer with
      | .accept => some (.accept, [Z])
      | .error => some (.reject, [Z])
      | .reduce r =>
          let full := (ruleAt G.augment r).2.length
          if hle : frames.len ≤ full then
            some (.pop ⟨r, ⟨full - frames.len, by omega⟩⟩ buffer, [Z])
          else
            some (.reject, [Z])
      | .shift =>
          match lookaheadHead k buffer with
          | none => some (.reject, [Z])
          | some a =>
              if hpush : frames.1.val + 1 < maxRhsLen G + 1 then
                let next := nextKernel G k kernel (symbol.terminal a)
                let frames' := frames.push next hpush
                if Buffered.lastBuffer hk buffer = none then
                  some (.parse1 frames' (Buffered.shiftBuffer hk buffer none), [Z])
                else
                  some (.refill1 frames' buffer, [Z])
              else
                some (.reject, [Z])
  | _ => none

public def linMachine (G : CF_grammar T) (k : ℕ) (hk : 0 < k) :
    DPDA (LinControl G k) (Option T) (Buffered.StackSymbol G k) where
  initial_state := linInitialControl G k
  start_symbol := none
  final_states := { LinControl.accept }
  transition := linInputTransition G k hk
  epsilon_transition := linEpsilonTransition G k hk
  no_mixed := by
    intro q Z heps x
    cases q <;> simp [linEpsilonTransition, linInputTransition] at heps ⊢

/-! ## `1`-Turn Bound on `linMachine` via `HasPhaseWitness` -/

@[reducible] public def linPhaseOf {G : CF_grammar T} {k : ℕ} :
    LinControl G k → Option (Fin 2)
  | .load _ _ => some 0
  | .parse0 _ _ => some 0
  | .refill0 _ _ => some 0
  | .pop _ _ => some 1
  | .parse1 _ _ => some 1
  | .refill1 _ _ => some 1
  | .accept => some 1
  | .reject => none

public theorem linMachine_hasPhaseWitness (G : CF_grammar T) (k : ℕ) (hk : 0 < k) :
    (linMachine G k hk).HasPhaseWitness 1 linPhaseOf where
  init := rfl
  step_valid := by
    classical
    rintro q p Z β (⟨x, htr⟩ | hε)
    · cases q with
      | load count buffer =>
          by_cases hc : count.val < k
          · cases x with
            | none =>
                simp only [linMachine, linInputTransition, hc, ↓reduceDIte,
                  Option.some.injEq, Prod.mk.injEq] at htr
                rcases htr with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
            | some a =>
                by_cases hfull : count.val + 1 = k <;>
                  simp only [linMachine, linInputTransition, hc, hfull, ↓reduceDIte, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at htr <;>
                  rcases htr with ⟨rfl, rfl⟩ <;>
                  exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
          · simp [linMachine, linInputTransition, hc] at htr
      | refill0 kernel buffer =>
          simp only [linMachine, linInputTransition, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
      | refill1 frames buffer =>
          simp only [linMachine, linInputTransition, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
      | parse0 _ _ | pop _ _ | parse1 _ _ | accept | reject =>
          simp [linMachine, linInputTransition] at htr
    · cases q with
      | load _ _ | refill0 _ _ | refill1 _ _ | accept | reject =>
          simp [linMachine, linEpsilonTransition] at hε
      | parse0 kernel buffer =>
          cases hact : tableAction G k kernel buffer with
          | accept =>
              simp only [linMachine, linEpsilonTransition, hact, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨1, rfl, rfl, by simp [DPDA.fitsPhase]⟩)
          | error =>
              simp only [linMachine, linEpsilonTransition, hact, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | reduce r =>
              simp only [linMachine, linEpsilonTransition, hact, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨1, rfl, rfl, by simp [DPDA.fitsPhase]⟩)
          | shift =>
              cases hhead : lookaheadHead k buffer with
              | none =>
                  simp only [linMachine, linEpsilonTransition, hact, hhead,
                    Option.some.injEq, Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              | some a =>
                  by_cases hlast : Buffered.lastBuffer hk buffer = none <;>
                    simp only [linMachine, linEpsilonTransition, hact, hhead, hlast,
                      ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hε <;>
                    rcases hε with ⟨rfl, rfl⟩ <;>
                    exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
      | pop cursor buffer =>
          by_cases hrem : 0 < cursor.remaining
          · cases Z with
            | none =>
                simp only [linMachine, linEpsilonTransition, hrem, ↓reduceDIte,
                  Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            | some _ =>
                simp only [linMachine, linEpsilonTransition, hrem, ↓reduceDIte,
                  Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
          · simp only [linMachine, linEpsilonTransition, hrem, ↓reduceDIte,
              Option.some.injEq, Prod.mk.injEq] at hε
            rcases hε with ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
      | parse1 frames buffer =>
          cases hact : tableAction G k frames.head buffer with
          | accept =>
              simp only [linMachine, linEpsilonTransition, hact, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
          | error =>
              simp only [linMachine, linEpsilonTransition, hact, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | reduce r =>
              by_cases hle : frames.len ≤ (ruleAt G.augment r).2.length
              · simp only [linMachine, linEpsilonTransition, hact, hle, ↓reduceDIte,
                  Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
              · simp only [linMachine, linEpsilonTransition, hact, hle, ↓reduceDIte,
                  Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | shift =>
              cases hhead : lookaheadHead k buffer with
              | none =>
                  simp only [linMachine, linEpsilonTransition, hact, hhead,
                    Option.some.injEq, Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              | some a =>
                  by_cases hpush : frames.1.val + 1 < maxRhsLen G + 1
                  · by_cases hlast : Buffered.lastBuffer hk buffer = none <;>
                      simp only [linMachine, linEpsilonTransition, hact, hhead, hpush, hlast,
                        ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hε <;>
                      rcases hε with ⟨rfl, rfl⟩ <;>
                      exact Or.inl ⟨rfl, by simp [DPDA.fitsPhase]⟩
                  · simp only [linMachine, linEpsilonTransition, hact, hhead, hpush,
                      ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hε
                    rcases hε with ⟨rfl, rfl⟩
                    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

public theorem is_kTurnDPDA_one_linMachine (G : CF_grammar T) (k : ℕ) (hk : 0 < k) :
    is_kTurnDPDA 1 (linMachine G k hk).acceptsByFinalState :=
  ⟨LinControl G k, Buffered.StackSymbol G k, inferInstance, inferInstance,
    linMachine G k hk, (linMachine_hasPhaseWitness G k hk).isSyntacticKTurn, rfl⟩

/-! ## Soundness: Unrolling `TopFrames` Simulates `Buffered.machine` -/

private theorem input_step_one {Q A S : Type} [Fintype Q] [Fintype A] [Fintype S]
    (M : DPDA Q A S) {q p : Q} {a : A} {input : List A} {Z : S} {stack β : List S}
    (h : M.transition q a Z = some (p, β)) :
    M.toPDA.Reaches₁ ⟨q, a :: input, Z :: stack⟩ ⟨p, input, β ++ stack⟩ :=
  Or.inl ⟨p, β, by simp [h], rfl⟩

private theorem epsilon_step_one {Q A S : Type} [Fintype Q] [Fintype A] [Fintype S]
    (M : DPDA Q A S) {q p : Q} {input : List A} {Z : S} {stack β : List S}
    (h : M.epsilon_transition q Z = some (p, β)) :
    M.toPDA.Reaches₁ ⟨q, input, Z :: stack⟩ ⟨p, input, β ++ stack⟩ := by
  cases input with
  | nil => exact ⟨p, β, by simp [h], rfl⟩
  | cons a input => exact Or.inr ⟨p, β, by simp [h], rfl⟩

private def toBufferedConf (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (c : PDA.conf (linMachine G k hk).toPDA) :
    Option (PDA.conf (Buffered.machine G k hk).toPDA) :=
  match c.state with
  | .load count buffer => some ⟨.load count buffer, c.input, c.stack⟩
  | .parse0 kernel buffer => some ⟨.parse kernel buffer, c.input, c.stack⟩
  | .refill0 kernel buffer => some ⟨.refill kernel buffer, c.input, c.stack⟩
  | .pop cursor buffer => some ⟨.pop cursor buffer, c.input, c.stack⟩
  | .parse1 frames buffer =>
      some ⟨.parse frames.head buffer, c.input, frames.toList.map some ++ c.stack⟩
  | .refill1 frames buffer =>
      some ⟨.refill frames.head buffer, c.input, frames.toList.map some ++ c.stack⟩
  | .accept => some ⟨.accept, c.input, c.stack⟩
  | .reject => none

private theorem buffered_pop_prefix (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (r : RuleIndex G.augment) (buffer : Lookahead T k)
    (input : List (Option T)) :
    ∀ (qs : List (KernelState G k)) (full : ℕ) (hfull : full ≤ (ruleAt G.augment r).2.length)
      (hle : qs.length ≤ full) (stack : List (Buffered.StackSymbol G k)),
      (Buffered.machine G k hk).toPDA.Reaches
        ⟨.pop ⟨r, ⟨full, by omega⟩⟩ buffer, input, qs.map some ++ stack⟩
        ⟨.pop ⟨r, ⟨full - qs.length, by omega⟩⟩ buffer, input, stack⟩
  | [], full, _, _, stack => by
      simpa using (ReflTransGen.refl : (Buffered.machine G k hk).toPDA.Reaches _ _)
  | q :: qs, full, hfull, hle, stack => by
      simp only [List.length_cons] at hle
      have hpos : 0 < Buffered.ReductionCursor.remaining ⟨r, ⟨full, by omega⟩⟩ := by
        change 0 < full; omega
      have heps : (Buffered.machine G k hk).epsilon_transition
          (.pop ⟨r, ⟨full, by omega⟩⟩ buffer) (some q) =
          some (.pop ⟨r, ⟨full - 1, by omega⟩⟩ buffer, []) := by
        simp [Buffered.machine, Buffered.epsilonTransition, hpos, Buffered.ReductionCursor.pred]
      have hstep := epsilon_step_one (Buffered.machine G k hk)
        (input := input) (stack := qs.map some ++ stack) heps
      have hrest := buffered_pop_prefix G k hk r buffer input qs (full - 1)
        (by omega) (by omega) stack
      have hsub : full - 1 - qs.length = full - (qs.length + 1) := by omega
      refine ReflTransGen.head (by simpa using hstep) ?_
      simpa [hsub] using hrest

private theorem no_step_from_linAccept (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {input : List (Option T)} {stack : List (Buffered.StackSymbol G k)}
    {d : PDA.conf (linMachine G k hk).toPDA} :
    ¬ (linMachine G k hk).toPDA.Reaches₁ ⟨.accept, input, stack⟩ d := by
  intro h
  cases stack with
  | nil => simp [PDA.Reaches₁, PDA.step] at h
  | cons Z rest =>
      rcases PDA.reaches₁_push h with ⟨_, _, _, _, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
        simp [linMachine, linInputTransition, linEpsilonTransition] at hm

private theorem reaches_from_linAccept_eq (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {input : List (Option T)} {stack : List (Buffered.StackSymbol G k)}
    {d : PDA.conf (linMachine G k hk).toPDA}
    (h : (linMachine G k hk).toPDA.Reaches ⟨.accept, input, stack⟩ d) :
    d = ⟨.accept, input, stack⟩ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact False.elim (no_step_from_linAccept G k hk hstep)

private theorem no_step_from_linReject (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {input : List (Option T)} {stack : List (Buffered.StackSymbol G k)}
    {d : PDA.conf (linMachine G k hk).toPDA} :
    ¬ (linMachine G k hk).toPDA.Reaches₁ ⟨.reject, input, stack⟩ d := by
  intro h
  cases stack with
  | nil => simp [PDA.Reaches₁, PDA.step] at h
  | cons Z rest =>
      rcases PDA.reaches₁_push h with ⟨_, _, _, _, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
        simp [linMachine, linInputTransition, linEpsilonTransition] at hm

private theorem reaches_from_linReject_eq (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {input : List (Option T)} {stack : List (Buffered.StackSymbol G k)}
    {d : PDA.conf (linMachine G k hk).toPDA}
    (h : (linMachine G k hk).toPDA.Reaches ⟨.reject, input, stack⟩ d) :
    d = ⟨.reject, input, stack⟩ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact False.elim (no_step_from_linReject G k hk hstep)

private theorem linMachine_step_simulates_to_accept (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {c d : PDA.conf (linMachine G k hk).toPDA}
    (hstep : (linMachine G k hk).toPDA.Reaches₁ c d)
    {finalStack : List (Buffered.StackSymbol G k)}
    (hrem : (linMachine G k hk).toPDA.Reaches d ⟨.accept, [], finalStack⟩)
    {bd : PDA.conf (Buffered.machine G k hk).toPDA}
    (hbd : toBufferedConf G k hk d = some bd)
    {bFinal : List (Buffered.StackSymbol G k)}
    (hbrem : (Buffered.machine G k hk).toPDA.Reaches bd ⟨.accept, [], bFinal⟩) :
    ∃ bc bFinal', toBufferedConf G k hk c = some bc ∧
      (Buffered.machine G k hk).toPDA.Reaches bc ⟨.accept, [], bFinal'⟩ := by
  classical
  have hdNotRej : d.state ≠ .reject := by
    intro hrej
    rcases d with ⟨ds, din, dstk⟩
    simp only at hrej; subst ds
    have heq := reaches_from_linReject_eq G k hk hrem
    cases heq
  rcases c with ⟨q, input, stack⟩
  cases stack with
  | nil => simp [PDA.Reaches₁, PDA.step] at hstep
  | cons Z rest =>
      rcases PDA.reaches₁_push hstep with hread | heps
      · rcases hread with ⟨x, input', p, β, rfl, rfl, hmem⟩
        have htr : linInputTransition G k hk q x Z = some (p, β) := by
          cases hm : linInputTransition G k hk q x Z <;>
            simp [linMachine, hm] at hmem
          exact congrArg some hmem.symm
        cases q with
        | load count buffer =>
            by_cases hc : count.val < k
            · cases x with
              | none =>
                  simp only [linInputTransition, hc, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at htr
                  rcases htr with ⟨rfl, rfl⟩
                  simp only [toBufferedConf, Option.some.injEq] at hbd
                  subst hbd
                  refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                  exact input_step_one (Buffered.machine G k hk)
                    (by simp [Buffered.machine, Buffered.inputTransition, hc])
              | some a =>
                  by_cases hfull : count.val + 1 = k <;>
                    simp only [linInputTransition, hc, hfull, ↓reduceDIte, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at htr <;>
                    rcases htr with ⟨rfl, rfl⟩ <;>
                    simp only [toBufferedConf, Option.some.injEq] at hbd <;>
                    subst hbd
                  · refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                    exact input_step_one (Buffered.machine G k hk)
                      (by simp [Buffered.machine, Buffered.inputTransition, hc, hfull])
                  · refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                    exact input_step_one (Buffered.machine G k hk)
                      (by simp [Buffered.machine, Buffered.inputTransition, hc, hfull])
            · simp [linInputTransition, hc] at htr
        | refill0 kernel buffer =>
            simp only [linInputTransition, Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            simp only [toBufferedConf, Option.some.injEq] at hbd
            subst hbd
            refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
            exact input_step_one (Buffered.machine G k hk)
              (by simp [Buffered.machine, Buffered.inputTransition])
        | refill1 frames buffer =>
            simp only [linInputTransition, Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            simp only [toBufferedConf, Option.some.injEq] at hbd
            subst hbd
            obtain ⟨ftail, hflist⟩ := frames.toList_eq_head_cons
            have htrBuf : (Buffered.machine G k hk).transition
                (.refill frames.head buffer) x (some frames.head) =
                some (.parse frames.head (Buffered.shiftBuffer hk buffer x),
                  [some frames.head]) := by
              simp [Buffered.machine, Buffered.inputTransition]
            refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
            have hs := input_step_one (Buffered.machine G k hk)
              (input := input') (stack := ftail.map some ++ Z :: rest) htrBuf
            simpa [hflist] using hs
        | parse0 _ _ | pop _ _ | parse1 _ _ | accept | reject =>
            simp [linInputTransition] at htr
      · rcases heps with ⟨p, β, rfl, hmem⟩
        have hε : linEpsilonTransition G k hk q Z = some (p, β) := by
          cases hm : linEpsilonTransition G k hk q Z <;>
            simp [linMachine, hm] at hmem
          exact congrArg some hmem.symm
        cases q with
        | load _ _ | refill0 _ _ | refill1 _ _ | accept | reject =>
            simp [linEpsilonTransition] at hε
        | parse0 kernel buffer =>
            cases hact : tableAction G k kernel buffer with
            | accept =>
                simp only [linEpsilonTransition, hact, Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                simp only [toBufferedConf, Option.some.injEq] at hbd; subst hbd
                refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                exact epsilon_step_one (Buffered.machine G k hk)
                  (by simp [Buffered.machine, Buffered.epsilonTransition, hact])
            | error =>
                simp only [linEpsilonTransition, hact, Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact False.elim (hdNotRej rfl)
            | reduce r =>
                simp only [linEpsilonTransition, hact, Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                simp only [toBufferedConf, Option.some.injEq] at hbd; subst hbd
                refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                exact epsilon_step_one (Buffered.machine G k hk)
                  (by simp [Buffered.machine, Buffered.epsilonTransition, hact])
            | shift =>
                cases hhead : lookaheadHead k buffer with
                | none =>
                    simp only [linEpsilonTransition, hact, hhead, Option.some.injEq,
                      Prod.mk.injEq] at hε
                    rcases hε with ⟨rfl, rfl⟩
                    exact False.elim (hdNotRej rfl)
                | some a =>
                    by_cases hlast : Buffered.lastBuffer hk buffer = none <;>
                      simp only [linEpsilonTransition, hact, hhead, hlast, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hε <;>
                      rcases hε with ⟨rfl, rfl⟩ <;>
                      simp only [toBufferedConf, Option.some.injEq] at hbd <;>
                      subst hbd
                    · refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                      exact epsilon_step_one (Buffered.machine G k hk)
                        (by simp [Buffered.machine, Buffered.epsilonTransition, hact, hhead, hlast])
                    · refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                      exact epsilon_step_one (Buffered.machine G k hk)
                        (by simp [Buffered.machine, Buffered.epsilonTransition, hact, hhead, hlast])
        | pop cursor buffer =>
            by_cases hremPos : 0 < cursor.remaining
            · cases Z with
              | none =>
                  simp only [linEpsilonTransition, hremPos, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  exact False.elim (hdNotRej rfl)
              | some qZ =>
                  simp only [linEpsilonTransition, hremPos, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  simp only [toBufferedConf, Option.some.injEq] at hbd; subst hbd
                  refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                  exact epsilon_step_one (Buffered.machine G k hk)
                    (by simp [Buffered.machine, Buffered.epsilonTransition, hremPos])
            · simp only [linEpsilonTransition, hremPos, ↓reduceDIte, Option.some.injEq,
                Prod.mk.injEq] at hε
              rcases hε with ⟨rfl, rfl⟩
              simp only [toBufferedConf, TopFrames.head_singleton, TopFrames.toList_singleton,
                List.map_cons, List.map_nil, Option.some.injEq] at hbd
              subst hbd
              let next := nextKernel G k (Buffered.kernelOfTop G k Z)
                (symbol.nonterminal (ruleAt G.augment cursor.rule).1)
              have hepsBuf : (Buffered.machine G k hk).epsilon_transition
                  (.pop cursor buffer) Z =
                  some (.parse next buffer, [some next, Z]) := by
                simp [Buffered.machine, Buffered.epsilonTransition, hremPos, next]
              refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
              simpa [next] using epsilon_step_one (Buffered.machine G k hk)
                (input := input) (stack := rest) hepsBuf
        | parse1 frames buffer =>
            obtain ⟨ftail, hflist⟩ := frames.toList_eq_head_cons
            cases hact : tableAction G k frames.head buffer with
            | accept =>
                simp only [linEpsilonTransition, hact, Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                have hdEq := reaches_from_linAccept_eq G k hk hrem
                obtain ⟨_, rfl, _⟩ := PDA.conf.mk.inj hdEq
                have hepsBuf : (Buffered.machine G k hk).epsilon_transition
                    (.parse frames.head buffer) (some frames.head) =
                    some (.accept, [some frames.head]) := by
                  simp [Buffered.machine, Buffered.epsilonTransition, hact]
                refine ⟨_, frames.toList.map some ++ Z :: rest, rfl,
                  ReflTransGen.single ?_⟩
                have hs := epsilon_step_one (Buffered.machine G k hk)
                  (input := []) (stack := ftail.map some ++ Z :: rest) hepsBuf
                simpa [hflist] using hs
            | error =>
                simp only [linEpsilonTransition, hact, Option.some.injEq, Prod.mk.injEq] at hε
                rcases hε with ⟨rfl, rfl⟩
                exact False.elim (hdNotRej rfl)
            | reduce r =>
                by_cases hle : frames.len ≤ (ruleAt G.augment r).2.length
                · simp only [linEpsilonTransition, hact, hle, ↓reduceDIte,
                    Option.some.injEq, Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  simp only [toBufferedConf, Option.some.injEq] at hbd; subst hbd
                  have hepsBuf : (Buffered.machine G k hk).epsilon_transition
                      (.parse frames.head buffer) (some frames.head) =
                      some (.pop (Buffered.fullCursor G r) buffer, [some frames.head]) := by
                    simp [Buffered.machine, Buffered.epsilonTransition, hact]
                  have hfirst : (Buffered.machine G k hk).toPDA.Reaches₁
                      ⟨.parse frames.head buffer, input, frames.toList.map some ++ Z :: rest⟩
                      ⟨.pop (Buffered.fullCursor G r) buffer, input,
                        frames.toList.map some ++ Z :: rest⟩ := by
                    have hs := epsilon_step_one (Buffered.machine G k hk)
                      (input := input) (stack := ftail.map some ++ Z :: rest) hepsBuf
                    simpa [hflist] using hs
                  have hpop := buffered_pop_prefix G k hk r buffer input frames.toList
                    (ruleAt G.augment r).2.length le_rfl
                    (by simpa [TopFrames.length_toList] using hle) (Z :: rest)
                  have hpop' : (Buffered.machine G k hk).toPDA.Reaches
                      ⟨.pop (Buffered.fullCursor G r) buffer, input,
                        frames.toList.map some ++ Z :: rest⟩
                      ⟨.pop ⟨r, ⟨(ruleAt G.augment r).2.length - frames.len, by omega⟩⟩ buffer,
                        input, Z :: rest⟩ := by
                    simpa [Buffered.fullCursor, TopFrames.length_toList] using hpop
                  exact ⟨_, bFinal, rfl,
                    (ReflTransGen.head hfirst hpop').trans hbrem⟩
                · simp only [linEpsilonTransition, hact, hle, ↓reduceDIte,
                    Option.some.injEq, Prod.mk.injEq] at hε
                  rcases hε with ⟨rfl, rfl⟩
                  exact False.elim (hdNotRej rfl)
            | shift =>
                cases hhead : lookaheadHead k buffer with
                | none =>
                    simp only [linEpsilonTransition, hact, hhead, Option.some.injEq,
                      Prod.mk.injEq] at hε
                    rcases hε with ⟨rfl, rfl⟩
                    exact False.elim (hdNotRej rfl)
                | some a =>
                    by_cases hpush : frames.1.val + 1 < maxRhsLen G + 1
                    · let next := nextKernel G k frames.head (symbol.terminal a)
                      by_cases hlast : Buffered.lastBuffer hk buffer = none <;>
                        simp only [linEpsilonTransition, hact, hhead, hpush, hlast,
                          ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hε <;>
                        rcases hε with ⟨rfl, rfl⟩ <;>
                        simp only [toBufferedConf, TopFrames.head_push, TopFrames.toList_push,
                          List.map_cons, Option.some.injEq] at hbd <;>
                        subst hbd
                      · have hepsBuf : (Buffered.machine G k hk).epsilon_transition
                            (.parse frames.head buffer) (some frames.head) =
                            some (.parse next (Buffered.shiftBuffer hk buffer none),
                              [some next, some frames.head]) := by
                          simp [Buffered.machine, Buffered.epsilonTransition,
                            hact, hhead, hlast, next]
                        refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                        have hs := epsilon_step_one (Buffered.machine G k hk)
                          (input := input) (stack := ftail.map some ++ Z :: rest) hepsBuf
                        simpa [hflist, next] using hs
                      · have hepsBuf : (Buffered.machine G k hk).epsilon_transition
                            (.parse frames.head buffer) (some frames.head) =
                            some (.refill next buffer,
                              [some next, some frames.head]) := by
                          simp [Buffered.machine, Buffered.epsilonTransition,
                            hact, hhead, hlast, next]
                        refine ⟨_, bFinal, rfl, ReflTransGen.head ?_ hbrem⟩
                        have hs := epsilon_step_one (Buffered.machine G k hk)
                          (input := input) (stack := ftail.map some ++ Z :: rest) hepsBuf
                        simpa [hflist, next] using hs
                    · simp only [linEpsilonTransition, hact, hhead, hpush, ↓reduceDIte,
                        Option.some.injEq, Prod.mk.injEq] at hε
                      rcases hε with ⟨rfl, rfl⟩
                      exact False.elim (hdNotRej rfl)

private theorem linMachine_reaches_accept_sound (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {c : PDA.conf (linMachine G k hk).toPDA} {finalStack : List (Buffered.StackSymbol G k)}
    (h : (linMachine G k hk).toPDA.Reaches c ⟨.accept, [], finalStack⟩) :
    ∃ bc bFinal, toBufferedConf G k hk c = some bc ∧
      (Buffered.machine G k hk).toPDA.Reaches bc ⟨.accept, [], bFinal⟩ := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
      exact ⟨⟨.accept, [], finalStack⟩, finalStack, rfl, ReflTransGen.refl⟩
  | @head c₁ c₂ hstep hrest ih =>
      obtain ⟨bc₂, bFinal, hbc₂, hbrem⟩ := ih
      exact linMachine_step_simulates_to_accept G k hk hstep hrest hbc₂ hbrem

public theorem linMachine_marked_sound (G : CF_grammar T) (k : ℕ) (hk : 0 < k) (w : List T)
    (h : w.map some ++ [none] ∈ (linMachine G k hk).acceptsByFinalState) :
    w ∈ CF_language G := by
  rcases h with ⟨qf, hqf, finalStack, hreach⟩
  have hqf' : qf = .accept := by simpa [linMachine] using hqf
  subst qf
  obtain ⟨bc, bFinal, hbc, hbReach⟩ := linMachine_reaches_accept_sound G k hk hreach
  simp only [linMachine, linInitialControl, toBufferedConf, Option.some.injEq] at hbc
  subst hbc
  have hbufAccept : w.map some ++ [none] ∈ (Buffered.machine G k hk).acceptsByFinalState :=
    ⟨.accept, by simp [Buffered.machine], bFinal, hbReach⟩
  exact CanonicalParser.accepts_sound G k
    (Buffered.canonical_of_marked_machine_accepts G k hk hbufAccept)

/-! ## Completeness: Reversing a Linear Rightmost Derivation on `linMachine` -/

private theorem linPreloadFrom (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (xs ys : List T) (hxs : xs.length < k) :
    (linMachine G k hk).toPDA.Reaches
      ⟨.load ⟨xs.length, by omega⟩ (observe k xs), ys.map some ++ [none], [none]⟩
      ⟨.parse0 (startKernel G k) (observe k (xs ++ ys)),
        Buffered.unreadAfter k (xs ++ ys), [none]⟩ := by
  induction ys generalizing xs with
  | nil =>
      have htr : (linMachine G k hk).transition
          (.load ⟨xs.length, by omega⟩ (observe k xs)) none none =
          some (.parse0 (startKernel G k) (Buffered.finishBuffer (observe k xs) xs.length),
            [none]) := by
        simp [linMachine, linInputTransition, hxs]
      have hstep := input_step_one (linMachine G k hk) (input := []) (stack := []) htr
      have hfinish := Buffered.finishBuffer_observe k xs hxs
      have hunread : Buffered.unreadAfter k xs = [] := by
        unfold Buffered.unreadAfter
        rw [if_neg (by omega)]
      simpa [hfinish, hunread] using ReflTransGen.single hstep
  | cons a ys ih =>
      have hbuffer := Buffered.setBuffer_observe_append_singleton k xs a hxs
      by_cases hfull : xs.length + 1 = k
      · have htr : (linMachine G k hk).transition
            (.load ⟨xs.length, by omega⟩ (observe k xs)) (some a) none =
            some (.parse0 (startKernel G k) (Buffered.setBuffer (observe k xs) xs.length (some a)),
              [none]) := by
          simp [linMachine, linInputTransition, hxs, hfull]
        have hstep := input_step_one (linMachine G k hk)
          (input := ys.map some ++ [none]) (stack := []) htr
        have hprefLen : (xs ++ [a]).length = k := by simp [hfull]
        have hobserve := Buffered.observe_append_of_length_eq k (xs ++ [a]) ys hprefLen
        have hunread := Buffered.unreadAfter_append_of_length_eq k (xs ++ [a]) ys hprefLen
        have hword : xs ++ a :: ys = (xs ++ [a]) ++ ys := by simp
        have hobserve' : observe k (xs ++ a :: ys) =
            Buffered.setBuffer (observe k xs) xs.length (some a) := by
          rw [hword, hobserve, hbuffer]
        have hunread' : Buffered.unreadAfter k (xs ++ a :: ys) = ys.map some ++ [none] := by
          rw [hword, hunread]
        simpa [hobserve', hunread'] using ReflTransGen.single hstep
      · have hshort : (xs ++ [a]).length < k := by simp; omega
        have htr : (linMachine G k hk).transition
            (.load ⟨xs.length, by omega⟩ (observe k xs)) (some a) none =
            some (.load ⟨(xs ++ [a]).length, by omega⟩ (observe k (xs ++ [a])), [none]) := by
          simp [linMachine, linInputTransition, hxs, hfull, hbuffer]
        have hstep : (linMachine G k hk).toPDA.Reaches₁
            ⟨.load ⟨xs.length, by omega⟩ (observe k xs),
              some a :: (ys.map some ++ [none]), [none]⟩
            ⟨.load ⟨(xs ++ [a]).length, by omega⟩ (observe k (xs ++ [a])),
              ys.map some ++ [none], [none]⟩ := by
          simpa using input_step_one (linMachine G k hk)
            (input := ys.map some ++ [none]) (stack := []) htr
        simpa [List.append_assoc] using (ReflTransGen.single hstep).trans (ih (xs ++ [a]) hshort)

private def linPhase0Conf (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (u input : List T) : PDA.conf (linMachine G k hk).toPDA :=
  let gamma := u.map (symbol.terminal (N := G.augment.nt))
  ⟨.parse0 (scanKernel G k gamma) (observe k input),
    Buffered.unreadAfter k input, Buffered.stackRep G k gamma⟩

private def pushTerminalsOnFrames (G : CF_grammar T) (k : ℕ)
    (prefixSyms : List (symbol T G.augment.nt)) (tf : TopFrames G k) :
    (v : List T) → (hv : tf.1.val + v.length < maxRhsLen G + 1) → TopFrames G k
  | [], _ => tf
  | a :: v, hv =>
      have hpush : tf.1.val + 1 < maxRhsLen G + 1 := by simp at hv; omega
      let next := nextKernel G k tf.head (symbol.terminal a)
      pushTerminalsOnFrames G k (prefixSyms ++ [symbol.terminal a]) (tf.push next hpush) v
        (by simp [TopFrames.push] at hv ⊢; omega)

private theorem pushTerminalsOnFrames_spec (G : CF_grammar T) (k : ℕ)
    (prefixSyms : List (symbol T G.augment.nt)) (tf : TopFrames G k)
    (htf : tf.head = scanKernel G k prefixSyms)
    (v : List T) (hv : tf.1.val + v.length < maxRhsLen G + 1) :
    (pushTerminalsOnFrames G k prefixSyms tf v hv).head =
        scanKernel G k (prefixSyms ++ v.map symbol.terminal) ∧
      (pushTerminalsOnFrames G k prefixSyms tf v hv).len = tf.len + v.length := by
  induction v generalizing prefixSyms tf with
  | nil => simp [pushTerminalsOnFrames, htf]
  | cons a v ih =>
      simp only [pushTerminalsOnFrames]
      have hpush : tf.1.val + 1 < maxRhsLen G + 1 := by simp at hv; omega
      have hnext : nextKernel G k tf.head (symbol.terminal a) =
          scanKernel G k (prefixSyms ++ [symbol.terminal a]) := by
        rw [htf]
        simp [nextKernel]
      obtain ⟨hhead, hlen⟩ := ih (prefixSyms ++ [symbol.terminal a])
        (tf.push (nextKernel G k tf.head (symbol.terminal a)) hpush)
        (by rw [TopFrames.head_push, hnext])
        (by simp [TopFrames.push] at hv ⊢; omega)
      refine ⟨?_, ?_⟩
      · simpa [List.append_assoc] using hhead
      · simp only [TopFrames.len_push, List.length_cons] at hlen ⊢
        omega

private theorem pushTerminalsOnFrames_append_singleton (G : CF_grammar T) (k : ℕ)
    (pref : List (symbol T G.augment.nt)) (tf : TopFrames G k) (v : List T) (a : T)
    (hv : tf.1.val + v.length < maxRhsLen G + 1)
    (hva : tf.1.val + (v ++ [a]).length < maxRhsLen G + 1)
    (hpush : (pushTerminalsOnFrames G k pref tf v hv).1.val + 1 < maxRhsLen G + 1) :
    (pushTerminalsOnFrames G k pref tf v hv).push
        (nextKernel G k (pushTerminalsOnFrames G k pref tf v hv).head (symbol.terminal a)) hpush =
      pushTerminalsOnFrames G k pref tf (v ++ [a]) hva := by
  induction v generalizing pref tf with
  | nil => rfl
  | cons b v ih =>
      simp only [List.cons_append, pushTerminalsOnFrames]
      exact ih (pref ++ [symbol.terminal b]) _ _ _ _

private def linFrames (G : CF_grammar T) (k : ℕ)
    (u : List T) (A : G.augment.nt) (v : List T) (hv : v.length ≤ maxRhsLen G) :
    TopFrames G k :=
  pushTerminalsOnFrames G k (u.map symbol.terminal ++ [symbol.nonterminal A])
    (TopFrames.singleton G k
      (scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A])))
    v (by change 0 + v.length < maxRhsLen G + 1; omega)

private theorem linFrames_head (G : CF_grammar T) (k : ℕ)
    (u : List T) (A : G.augment.nt) (v : List T) (hv : v.length ≤ maxRhsLen G) :
    (linFrames G k u A v hv).head =
      scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A] ++ v.map symbol.terminal) :=
  (pushTerminalsOnFrames_spec G k _ _ rfl v _).1

private theorem linFrames_len (G : CF_grammar T) (k : ℕ)
    (u : List T) (A : G.augment.nt) (v : List T) (hv : v.length ≤ maxRhsLen G) :
    (linFrames G k u A v hv).len = v.length + 1 := by
  have h := (pushTerminalsOnFrames_spec G k
    (u.map symbol.terminal ++ [symbol.nonterminal A])
    (TopFrames.singleton G k (scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A])))
    rfl v (by change 0 + v.length < maxRhsLen G + 1; omega)).2
  simpa [linFrames] using (show _ = 1 + v.length from h).trans (Nat.add_comm _ _)

private theorem linFrames_append_singleton (G : CF_grammar T) (k : ℕ)
    (u : List T) (A : G.augment.nt) (v : List T) (a : T)
    (hv : v.length ≤ maxRhsLen G)
    (hva : (v ++ [a]).length ≤ maxRhsLen G)
    (hpush : (linFrames G k u A v hv).1.val + 1 < maxRhsLen G + 1) :
    (linFrames G k u A v hv).push
        (nextKernel G k (linFrames G k u A v hv).head (symbol.terminal a)) hpush =
      linFrames G k u A (v ++ [a]) hva :=
  pushTerminalsOnFrames_append_singleton G k _ _ v a _ _ hpush

private def linPhase1Conf (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (u : List T) (A : G.augment.nt) (v : List T) (hv : v.length ≤ maxRhsLen G)
    (input : List T) : PDA.conf (linMachine G k hk).toPDA :=
  ⟨.parse1 (linFrames G k u A v hv) (observe k input),
    Buffered.unreadAfter k input,
    Buffered.stackRep G k (u.map (symbol.terminal (N := G.augment.nt)))⟩

omit [Fintype T] in
private theorem unreadAfter_cons_of_last_none (k : ℕ) (hk : 0 < k) (a : T) (w : List T)
    (hlast : Buffered.lastBuffer hk (observe k (a :: w)) = none) :
    Buffered.unreadAfter k (a :: w) = Buffered.unreadAfter k w := by
  rw [Buffered.lastBuffer_observe] at hlast
  have hshort : (a :: w).length < k := by
    by_contra hnot
    have hindex : k - 1 < (a :: w).length := by omega
    rw [List.getElem?_eq_getElem hindex] at hlast
    simp at hlast
  unfold Buffered.unreadAfter
  rw [if_neg (by omega), if_neg (by simp at hshort; omega)]

private theorem linMachine_shift0 (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {u : List T} {a : T} {w : List T}
    (haction : tableAction G k (scanKernel G k (u.map symbol.terminal))
      (observe k (a :: w)) = .shift) :
    (linMachine G k hk).toPDA.Reaches
      (linPhase0Conf G k hk u (a :: w))
      (linPhase0Conf G k hk (u ++ [a]) w) := by
  obtain ⟨Z, rest, hstack, _⟩ := Buffered.stackRep_top G k
    (u.map (symbol.terminal (N := G.augment.nt)))
  let next := nextKernel G k (scanKernel G k (u.map symbol.terminal)) (symbol.terminal a)
  have hnext : next = scanKernel G k ((u ++ [a]).map symbol.terminal) := by
    simp [next, nextKernel, List.map_append]
  have hstackNext : some next :: Z :: rest =
      Buffered.stackRep G k ((u ++ [a]).map symbol.terminal) := by
    rw [hnext, ← hstack]
    simp [List.map_append, Buffered.stackRep_append_singleton]
  by_cases hlast : Buffered.lastBuffer hk (observe k (a :: w)) = none
  · have heps : (linMachine G k hk).epsilon_transition
        (.parse0 (scanKernel G k (u.map symbol.terminal)) (observe k (a :: w))) Z =
        some (.parse0 next (Buffered.shiftBuffer hk (observe k (a :: w)) none),
          [some next, Z]) := by
      simp [linMachine, linEpsilonTransition, haction,
        lookaheadHead_observe_cons k hk a w, hlast, next]
    have hstep := epsilon_step_one (linMachine G k hk)
      (input := Buffered.unreadAfter k (a :: w)) (stack := rest) heps
    have hbuf := Buffered.shiftBuffer_observe_cons_of_last_none k hk a w hlast
    have hunread := unreadAfter_cons_of_last_none k hk a w hlast
    refine ReflTransGen.single ?_
    rw [linPhase0Conf, linPhase0Conf]
    rw [hstack, ← hstackNext, ← hnext, ← hbuf, ← hunread]
    exact hstep
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hlast
    obtain ⟨x, xs, hunread, hxs, hbuf⟩ := Buffered.unreadAfter_cons_split k hk a w hb
    have heps : (linMachine G k hk).epsilon_transition
        (.parse0 (scanKernel G k (u.map symbol.terminal)) (observe k (a :: w))) Z =
        some (.refill0 next (observe k (a :: w)), [some next, Z]) := by
      simp [linMachine, linEpsilonTransition, haction,
        lookaheadHead_observe_cons k hk a w, hb, next]
    have hs₁ : (linMachine G k hk).toPDA.Reaches₁
        (linPhase0Conf G k hk u (a :: w))
        ⟨.refill0 next (observe k (a :: w)), x :: xs, some next :: Z :: rest⟩ := by
      have hraw := epsilon_step_one (linMachine G k hk) (input := x :: xs) (stack := rest) heps
      rw [linPhase0Conf, hstack, hunread]
      exact hraw
    have htr : (linMachine G k hk).transition
        (.refill0 next (observe k (a :: w))) x (some next) =
        some (.parse0 next (Buffered.shiftBuffer hk (observe k (a :: w)) x), [some next]) := by
      simp [linMachine, linInputTransition]
    have hs₂ : (linMachine G k hk).toPDA.Reaches₁
        ⟨.refill0 next (observe k (a :: w)), x :: xs, some next :: Z :: rest⟩
        (linPhase0Conf G k hk (u ++ [a]) w) := by
      have hraw := input_step_one (linMachine G k hk) (input := xs) (stack := Z :: rest) htr
      rw [linPhase0Conf, ← hstackNext, ← hnext, ← hbuf, ← hxs]
      exact hraw
    exact ReflTransGen.head hs₁ (ReflTransGen.single hs₂)

private theorem linMachine_shifts0 (G : CF_grammar T) (k : ℕ) (hk : 0 < k) (hLR : G.IsLRk k)
    {r : RuleIndex G.augment} {p : List (symbol T G.augment.nt)} {u s x : List T}
    (hpre : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (p ++ [symbol.nonterminal (ruleAt G.augment r).1] ++ s.map symbol.terminal))
    (hboundary : p ++ (ruleAt G.augment r).2 =
      u.map symbol.terminal ++ x.map symbol.terminal) :
    (linMachine G k hk).toPDA.Reaches
      (linPhase0Conf G k hk u (x ++ s))
      (linPhase0Conf G k hk (u ++ x) s) := by
  induction x generalizing u with
  | nil =>
      simpa using (ReflTransGen.refl : (linMachine G k hk).toPDA.Reaches _ _)
  | cons a x ih =>
      have hshift := tableAction_shift_before_handle G k hk hLR hpre hboundary
      have hstep := linMachine_shift0 G k hk hshift
      have hboundary' : p ++ (ruleAt G.augment r).2 =
          (u ++ [a]).map symbol.terminal ++ x.map symbol.terminal := by
        simpa [List.map_append, List.append_assoc] using hboundary
      simpa [List.append_assoc] using hstep.trans (ih hboundary')

private theorem linMachine_shift1 (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {u : List T} {A : G.augment.nt} {v : List T} {a : T} {w : List T}
    (hv : v.length ≤ maxRhsLen G)
    (hva : (v ++ [a]).length ≤ maxRhsLen G)
    (haction : tableAction G k
      (scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A] ++ v.map symbol.terminal))
      (observe k (a :: w)) = .shift) :
    (linMachine G k hk).toPDA.Reaches
      (linPhase1Conf G k hk u A v hv (a :: w))
      (linPhase1Conf G k hk u A (v ++ [a]) hva w) := by
  let frames := linFrames G k u A v hv
  have hfhead : frames.head =
      scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A] ++ v.map symbol.terminal) :=
    linFrames_head G k u A v hv
  have hpush : frames.1.val + 1 < maxRhsLen G + 1 := by
    have hlen : frames.len = v.length + 1 := linFrames_len G k u A v hv
    unfold TopFrames.len at hlen
    simp at hva
    omega
  have hframesNext : frames.push (nextKernel G k frames.head (symbol.terminal a)) hpush =
      linFrames G k u A (v ++ [a]) hva :=
    linFrames_append_singleton G k u A v a hv hva hpush
  obtain ⟨Z, rest, hstack, _⟩ := Buffered.stackRep_top G k
    (u.map (symbol.terminal (N := G.augment.nt)))
  have hact' : tableAction G k frames.head (observe k (a :: w)) = .shift := by
    rwa [hfhead]
  by_cases hlast : Buffered.lastBuffer hk (observe k (a :: w)) = none
  · have heps : (linMachine G k hk).epsilon_transition
        (.parse1 frames (observe k (a :: w))) Z =
        some (.parse1 (linFrames G k u A (v ++ [a]) hva)
            (Buffered.shiftBuffer hk (observe k (a :: w)) none), [Z]) := by
      simp [linMachine, linEpsilonTransition, hact',
        lookaheadHead_observe_cons k hk a w, hpush, hlast, hframesNext]
    have hstep := epsilon_step_one (linMachine G k hk)
      (input := Buffered.unreadAfter k (a :: w)) (stack := rest) heps
    have hbuf := Buffered.shiftBuffer_observe_cons_of_last_none k hk a w hlast
    have hunread := unreadAfter_cons_of_last_none k hk a w hlast
    refine ReflTransGen.single ?_
    simpa [linPhase1Conf, frames, hstack, hbuf, hunread] using hstep
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hlast
    obtain ⟨x, xs, hunread, hxs, hbuf⟩ := Buffered.unreadAfter_cons_split k hk a w hb
    let frames' := linFrames G k u A (v ++ [a]) hva
    have heps : (linMachine G k hk).epsilon_transition
        (.parse1 frames (observe k (a :: w))) Z =
        some (.refill1 frames' (observe k (a :: w)), [Z]) := by
      simp [linMachine, linEpsilonTransition, hact',
        lookaheadHead_observe_cons k hk a w, hpush, hb, frames', hframesNext]
    have hs₁ : (linMachine G k hk).toPDA.Reaches₁
        (linPhase1Conf G k hk u A v hv (a :: w))
        ⟨.refill1 frames' (observe k (a :: w)), x :: xs, Z :: rest⟩ := by
      have hraw := epsilon_step_one (linMachine G k hk) (input := x :: xs) (stack := rest) heps
      simpa [linPhase1Conf, frames, hstack, hunread] using hraw
    have htr : (linMachine G k hk).transition
        (.refill1 frames' (observe k (a :: w))) x Z =
        some (.parse1 frames' (Buffered.shiftBuffer hk (observe k (a :: w)) x), [Z]) := by
      simp [linMachine, linInputTransition]
    have hs₂ : (linMachine G k hk).toPDA.Reaches₁
        ⟨.refill1 frames' (observe k (a :: w)), x :: xs, Z :: rest⟩
        (linPhase1Conf G k hk u A (v ++ [a]) hva w) := by
      have hraw := input_step_one (linMachine G k hk) (input := xs) (stack := rest) htr
      simpa [linPhase1Conf, frames', hstack, hbuf, hxs] using hraw
    exact ReflTransGen.head hs₁ (ReflTransGen.single hs₂)

private theorem linMachine_shifts1 (G : CF_grammar T) (k : ℕ) (hk : 0 < k) (hLR : G.IsLRk k)
    {r : RuleIndex G.augment} {p : List (symbol T G.augment.nt)}
    {u v s x : List T} {A : G.augment.nt}
    (hv : v.length ≤ maxRhsLen G)
    (hvx : (v ++ x).length ≤ maxRhsLen G)
    (hpre : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (p ++ [symbol.nonterminal (ruleAt G.augment r).1] ++ s.map symbol.terminal))
    (hboundary : p ++ (ruleAt G.augment r).2 =
      (u.map symbol.terminal ++ [symbol.nonterminal A] ++ v.map symbol.terminal) ++
        x.map symbol.terminal) :
    (linMachine G k hk).toPDA.Reaches
      (linPhase1Conf G k hk u A v hv (x ++ s))
      (linPhase1Conf G k hk u A (v ++ x) hvx s) := by
  induction x generalizing v with
  | nil =>
      have heq : v ++ [] = v := List.append_nil v
      revert hvx
      rw [heq]
      intro hvx
      exact ReflTransGen.refl
  | cons a x ih =>
      have hva : (v ++ [a]).length ≤ maxRhsLen G := by simp at hvx ⊢; omega
      have hshift := tableAction_shift_before_handle G k hk hLR hpre hboundary
      have hstep := linMachine_shift1 G k hk hv hva hshift
      have hvx' : ((v ++ [a]) ++ x).length ≤ maxRhsLen G := by simpa [List.append_assoc] using hvx
      have hboundary' : p ++ (ruleAt G.augment r).2 =
          (u.map symbol.terminal ++ [symbol.nonterminal A] ++ (v ++ [a]).map symbol.terminal) ++
            x.map symbol.terminal := by
        simpa [List.map_append, List.append_assoc] using hboundary
      have hrest := ih hva hvx' hboundary'
      refine hstep.trans ?_
      have hassoc : (v ++ [a]) ++ x = v ++ (a :: x) := by simp
      revert hvx' hrest
      rw [hassoc]
      intro hvx' hrest
      exact hrest

private theorem linPopFrames (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    (cursor : Buffered.ReductionCursor G) (buffer : Lookahead T k)
    (input : List (Option T)) (frames : List (Buffered.StackSymbol G k))
    (Z : Buffered.StackSymbol G k) (rest : List (Buffered.StackSymbol G k))
    (hlen : frames.length = cursor.remaining)
    (hframes : ∀ Y ∈ frames, Y ≠ none) :
    (linMachine G k hk).toPDA.Reaches
      ⟨.pop cursor buffer, input, frames ++ Z :: rest⟩
      ⟨.parse1 (TopFrames.singleton G k
          (nextKernel G k (Buffered.kernelOfTop G k Z)
            (symbol.nonterminal (ruleAt G.augment cursor.rule).1))) buffer,
        input, Z :: rest⟩ := by
  induction frames generalizing cursor with
  | nil =>
      simp only [List.length_nil] at hlen
      have hzero : ¬ 0 < cursor.remaining := by omega
      have heps : (linMachine G k hk).epsilon_transition (.pop cursor buffer) Z =
          some (.parse1 (TopFrames.singleton G k
              (nextKernel G k (Buffered.kernelOfTop G k Z)
                (symbol.nonterminal (ruleAt G.augment cursor.rule).1))) buffer, [Z]) := by
        simp [linMachine, linEpsilonTransition, hzero]
      exact ReflTransGen.single
        (by simpa using epsilon_step_one (linMachine G k hk) (input := input) (stack := rest) heps)
  | cons Y frames ih =>
      simp only [List.length_cons] at hlen
      have hpos : 0 < cursor.remaining := by omega
      have hY : Y ≠ none := hframes Y List.mem_cons_self
      cases Y with
      | none => exact False.elim (hY rfl)
      | some qY =>
          have heps : (linMachine G k hk).epsilon_transition (.pop cursor buffer) (some qY) =
              some (.pop (cursor.pred hpos) buffer, []) := by
            simp [linMachine, linEpsilonTransition, hpos]
          have hfirst := epsilon_step_one (linMachine G k hk)
            (input := input) (stack := frames ++ Z :: rest) heps
          have htail := ih (cursor.pred hpos)
            (by change frames.length = cursor.2.val - 1; change frames.length + 1 = cursor.2.val at hlen; omega)
            (fun X hX => hframes X (List.mem_cons_of_mem _ hX))
          refine ReflTransGen.head (by simpa using hfirst) ?_
          simpa [Buffered.ReductionCursor.pred, Buffered.ReductionCursor.rule] using htail

private theorem linMachine_accept1 (G : CF_grammar T) (k : ℕ) (hk : 0 < k)
    {u v : List T} {A : G.augment.nt} (hv : v.length ≤ maxRhsLen G)
    (haction : tableAction G k
      (scanKernel G k (u.map symbol.terminal ++ [symbol.nonterminal A] ++ v.map symbol.terminal))
      (eofLookahead T k) = .accept) :
    ∃ finalStack, (linMachine G k hk).toPDA.Reaches
      (linPhase1Conf G k hk u A v hv [])
      ⟨.accept, [], finalStack⟩ := by
  obtain ⟨Z, rest, hstack, _⟩ := Buffered.stackRep_top G k
    (u.map (symbol.terminal (N := G.augment.nt)))
  have hfhead := linFrames_head G k u A v hv
  have hact' : tableAction G k (linFrames G k u A v hv).head (eofLookahead T k) = .accept := by
    rwa [hfhead]
  have heps : (linMachine G k hk).epsilon_transition
      (.parse1 (linFrames G k u A v hv) (observe k ([] : List T))) Z =
      some (.accept, [Z]) := by
    simp [linMachine, linEpsilonTransition, observe_nil, hact']
  have hunread : Buffered.unreadAfter k ([] : List T) = [] := by
    unfold Buffered.unreadAfter
    simp only [List.length_nil]
    rw [if_neg (by omega)]
  refine ⟨Z :: rest, ReflTransGen.single ?_⟩
  simpa [linPhase1Conf, hstack, hunread] using
    epsilon_step_one (linMachine G k hk) (input := []) (stack := rest) heps

/-- Reversal of a counted rightmost derivation on `linMachine` from a Phase-`1` boundary
configuration `(u_g, A, [], input)` (`A ≠ none`). -/
private theorem linParsesBack1 (G : CF_grammar T) (hLin : G.IsLinear)
    (k : ℕ) (hk : 0 < k) (hLR : G.IsLRk k) :
    ∀ {n : ℕ} {start target : List (symbol T G.augment.nt)}
      (_h : G.augment.DerivesRightmostIn n start target)
      {u_g : List T} {A : G.augment.nt} {input : List T}
      (_hstart : start = [symbol.nonterminal G.augment.initial])
      (_htarget : target = (u_g.map symbol.terminal ++ [symbol.nonterminal A]) ++
        input.map symbol.terminal)
      (_hA : A ≠ none),
      ∃ finalStack, (linMachine G k hk).toPDA.Reaches
        (linPhase1Conf G k hk u_g A [] (by simp) input)
        ⟨.accept, [], finalStack⟩ := by
  intro n start target h
  induction h with
  | refl =>
      intro u_g A input hstart htarget hA
      have hmem : symbol.nonterminal A ∈
          ([symbol.nonterminal G.augment.initial] : List (symbol T G.augment.nt)) := by
        rw [← hstart, htarget]
        simp
      have hAeq : A = G.augment.initial := symbol.nonterminal.inj (List.mem_singleton.mp hmem)
      exact False.elim (hA hAeq)
  | @tail n start middle target hprev hstep ih =>
      intro u_g A input hstart htarget hA
      rcases hstep with ⟨rule, hrule, p, s, hsource, htargetStep⟩
      obtain ⟨ri, hri⟩ := List.get_of_mem hrule
      have hri' : ruleAt G.augment ri = rule := hri
      have hpre : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
          (p ++ [symbol.nonterminal rule.1] ++ s.map symbol.terminal) := by
        rw [← hsource, ← hstart]
        exact hprev.derives
      obtain ⟨u_p, rfl⟩ := prehandle_prefix_map_terminal hLin hpre
      have heq : (u_g.map symbol.terminal ++ [symbol.nonterminal A]) ++ input.map symbol.terminal =
          (u_p.map symbol.terminal ++ rule.2) ++ s.map symbol.terminal :=
        htarget.symm.trans htargetStep
      obtain ⟨x, hboundary, hinput⟩ := split_at_handle_boundary
        (Or.inr ⟨u_g.map symbol.terminal, A, rfl⟩) heq
      -- Since `G.augment` is linear and `rule.2` must contain `nonterminal A`, decompose `rule.2`!
      have hruleLin := augment_linear_of_isLinear hLin rule hrule
      have hhasNT : ∃ u_r v_r : List T,
          rule.2 = u_r.map symbol.terminal ++ [symbol.nonterminal A] ++ v_r.map symbol.terminal ∧
          u_p ++ u_r = u_g ∧ v_r = x := by
        rcases hruleLin with hterm | ⟨u_r, B, v_r, hrhs⟩
        · exfalso
          have hmem : symbol.nonterminal A ∈ u_p.map symbol.terminal ++ rule.2 := by
            rw [hboundary]
            simp
          rcases List.mem_append.mp hmem with hm | hm
          · simp at hm
          · rcases hterm _ hm with ⟨t, ht⟩
            cases ht
        · rw [hrhs] at hboundary
          have hsplit : (u_p ++ u_r).map symbol.terminal ++ [symbol.nonterminal B] ++
              v_r.map symbol.terminal =
              u_g.map symbol.terminal ++ [symbol.nonterminal A] ++ x.map symbol.terminal := by
            simpa [List.map_append, List.append_assoc] using hboundary
          obtain ⟨hu, rfl, hv⟩ := map_terminal_nonterminal_split_unique hsplit
          exact ⟨u_r, v_r, hrhs, hu, hv⟩
      obtain ⟨u_r, v_r, hrhs, hug, hvxEq⟩ := hhasNT
      subst v_r
      have hxBound : x.length ≤ maxRhsLen G := by
        have h1 := rhs_length_le_maxRhsLen G hrule
        rw [hrhs] at h1
        simp only [List.length_append, List.length_map, List.length_singleton] at h1
        omega
      have hpre' : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
          (u_p.map symbol.terminal ++ [symbol.nonterminal (ruleAt G.augment ri).1] ++
            s.map symbol.terminal) := by
        simpa [hri'] using hpre
      have hshifts : (linMachine G k hk).toPDA.Reaches
          (linPhase1Conf G k hk u_g A [] (by simp) input)
          (linPhase1Conf G k hk u_g A x hxBound s) := by
        rw [hinput]
        simpa using linMachine_shifts1 G k hk hLR (v := []) (by simp)
          (by simpa using hxBound) hpre'
          (by simpa [hri'] using hboundary)
      have hstate := stateReduction_of_prehandle G k hpre'
      obtain ⟨chosen, hchosen, hchosenRule⟩ :=
        reductionItem?_rule_eq_of_stateReduction G k hLR hstate
      have hscanEq : u_p.map symbol.terminal ++ (ruleAt G.augment ri).2 =
          u_g.map symbol.terminal ++ [symbol.nonterminal A] ++ x.map symbol.terminal := by
        simpa [hri', List.append_assoc] using hboundary
      by_cases hstartIdx : chosen.rule = startRuleIndex G
      · have haction : tableAction G k
            (scanKernel G k (u_g.map symbol.terminal ++ [symbol.nonterminal A] ++ x.map symbol.terminal))
            (observe k s) = .accept := by
          rw [← hscanEq]
          exact (tableAction_accept_iff G k _ _).2 ⟨chosen, hchosen, hstartIdx⟩
        have hhead : (ruleAt G.augment ri).1 = none := by
          rw [← hchosenRule, hstartIdx, ruleAt_startRuleIndex]
          rfl
        have hpreRoot : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
            (u_p.map symbol.terminal ++ [symbol.nonterminal none] ++ s.map symbol.terminal) := by
          rw [← hhead]
          exact hpre'
        obtain ⟨_, rfl⟩ := fresh_prehandle_eq_root G hpreRoot
        obtain ⟨finalStack, hacc⟩ := linMachine_accept1 G k hk hxBound
          (by simpa [observe, eofLookahead] using haction)
        exact ⟨finalStack, hshifts.trans hacc⟩
      · have haction : tableAction G k
            (scanKernel G k (u_g.map symbol.terminal ++ [symbol.nonterminal A] ++ x.map symbol.terminal))
            (observe k s) = .reduce chosen.rule := by
          rw [← hscanEq]
          exact (tableAction_reduce_iff G k _ _ _).2 ⟨chosen, hchosen, hstartIdx, rfl⟩
        have hrhsChosen : (ruleAt G.augment chosen.rule).2 =
            u_r.map symbol.terminal ++ [symbol.nonterminal A] ++ x.map symbol.terminal := by
          rw [hchosenRule, hri', hrhs]
        have hheadChosen : (ruleAt G.augment chosen.rule).1 = rule.1 := by
          rw [hchosenRule, hri']
        have hnotNone : rule.1 ≠ none := by
          intro hnone
          apply hstartIdx
          apply augment_ruleIndex_eq_start_of_fst_eq_none G
          rw [hheadChosen, hnone]
        -- Execute 1 reduce step in `parse1` + `u_r.length` pops in `pop`!
        let frames := linFrames G k u_g A x hxBound
        have hflen : frames.len = x.length + 1 := linFrames_len G k u_g A x hxBound
        have hfullLen : (ruleAt G.augment chosen.rule).2.length = u_r.length + 1 + x.length := by
          rw [hrhsChosen]
          simp
          omega
        have hleFull : frames.len ≤ (ruleAt G.augment chosen.rule).2.length := by omega
        obtain ⟨Ztop, restTop, hugStack, _⟩ := Buffered.stackRep_top G k
          (u_g.map (symbol.terminal (N := G.augment.nt)))
        have hfhead := linFrames_head G k u_g A x hxBound
        have hepsRed : (linMachine G k hk).epsilon_transition
            (.parse1 frames (observe k s)) Ztop =
            some (.pop ⟨chosen.rule, ⟨(ruleAt G.augment chosen.rule).2.length - frames.len, by omega⟩⟩
              (observe k s), [Ztop]) := by
          have hactFrames : tableAction G k frames.head (observe k s) = .reduce chosen.rule := by
            rwa [hfhead]
          simp [linMachine, linEpsilonTransition, hactFrames, hleFull]
        have hstepRed : (linMachine G k hk).toPDA.Reaches₁
            (linPhase1Conf G k hk u_g A x hxBound s)
            ⟨.pop ⟨chosen.rule, ⟨(ruleAt G.augment chosen.rule).2.length - frames.len, by omega⟩⟩
              (observe k s), Buffered.unreadAfter k s,
              Buffered.stackRep G k (u_g.map symbol.terminal)⟩ := by
          have hraw := epsilon_step_one (linMachine G k hk)
            (input := Buffered.unreadAfter k s) (stack := restTop) hepsRed
          simpa [linPhase1Conf, frames, hugStack] using hraw
        obtain ⟨framesUr, hframesUrLen, hframesUrSome, hframesUrRep⟩ :=
          Buffered.stackRep_append_frames G k
            (u_p.map (symbol.terminal (N := G.augment.nt)))
            (u_r.map (symbol.terminal (N := G.augment.nt)))
        obtain ⟨Zp, restp, hupStack, hpTop⟩ := Buffered.stackRep_top G k
          (u_p.map (symbol.terminal (N := G.augment.nt)))
        have hugRep : Buffered.stackRep G k (u_g.map (symbol.terminal (N := G.augment.nt))) =
            framesUr ++ Zp :: restp := by
          rw [← hug, List.map_append, hframesUrRep, hupStack]
        have hremEq : framesUr.length = Buffered.ReductionCursor.remaining
            ⟨chosen.rule, ⟨(ruleAt G.augment chosen.rule).2.length - frames.len, by omega⟩⟩ := by
          change framesUr.length = (ruleAt G.augment chosen.rule).2.length - frames.len
          rw [hframesUrLen, List.length_map]
          omega
        have hpop := linPopFrames G k hk
          ⟨chosen.rule, ⟨(ruleAt G.augment chosen.rule).2.length - frames.len, by omega⟩⟩
          (observe k s) (Buffered.unreadAfter k s) framesUr Zp restp hremEq hframesUrSome
        have hnextKer : TopFrames.singleton G k
              (nextKernel G k (Buffered.kernelOfTop G k Zp) (symbol.nonterminal rule.1)) =
            linFrames G k u_p rule.1 [] (by simp) := by
          rw [hpTop]
          simp [linFrames, pushTerminalsOnFrames, nextKernel]
        have hpop' : (linMachine G k hk).toPDA.Reaches
            ⟨.pop ⟨chosen.rule, ⟨(ruleAt G.augment chosen.rule).2.length - frames.len, by omega⟩⟩
              (observe k s), Buffered.unreadAfter k s,
              Buffered.stackRep G k (u_g.map symbol.terminal)⟩
            (linPhase1Conf G k hk u_p rule.1 [] (by simp) s) := by
          simpa [hugRep, Buffered.ReductionCursor.rule, hheadChosen, hnextKer,
            linPhase1Conf, hupStack] using hpop
        obtain ⟨finalStack, hfinish⟩ := ih hstart
          (by simpa [List.append_assoc] using hsource) hnotNone
        exact ⟨finalStack, hshifts.trans ((ReflTransGen.head hstepRed hpop').trans hfinish)⟩

omit [Fintype T] in
private theorem derivesRightmostIn_last_step {H : CF_grammar T}
    {n : ℕ} {start target : List (symbol T H.nt)}
    (h : H.DerivesRightmostIn n start target) (hne : start ≠ target) :
    ∃ m middle, H.DerivesRightmostIn m start middle ∧ H.ProducesRightmost middle target := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail hprev hstep => exact ⟨_, _, hprev, hstep⟩

public theorem linMachine_marked_complete (G : CF_grammar T) (hLin : G.IsLinear)
    (k : ℕ) (hk : 0 < k) (hLR : G.IsLRk k) {w : List T} (hw : w ∈ CF_language G) :
    w.map some ++ [none] ∈ (linMachine G k hk).acceptsByFinalState := by
  change CF_derives G [symbol.nonterminal G.initial] (w.map symbol.terminal) at hw
  have hright := CF_grammar.derivesRightmost_of_derives hw
  have haug := CF_grammar.augment_derivesRightmost G hright
  rw [CF_grammar.augmentString_map_terminal] at haug
  change G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
    (w.map (symbol.terminal (N := G.augment.nt))) at haug
  obtain ⟨n, hn⟩ := CF_grammar.exists_derivesRightmostIn_of_derivesRightmost haug
  have hne : ([symbol.nonterminal G.augment.initial] : List (symbol T G.augment.nt)) ≠
      w.map symbol.terminal := by
    intro heq
    have hmem : symbol.nonterminal G.augment.initial ∈
        (w.map symbol.terminal : List (symbol T G.augment.nt)) := by
      rw [← heq]
      simp
    simp at hmem
  obtain ⟨m, middle, hprev, hstep⟩ := derivesRightmostIn_last_step hn hne
  rcases hstep with ⟨rule, hrule, p, s, hsource, htargetStep⟩
  obtain ⟨ri, hri⟩ := List.get_of_mem hrule
  have hri' : ruleAt G.augment ri = rule := hri
  have hpre : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (p ++ [symbol.nonterminal rule.1] ++ s.map symbol.terminal) :=
    hsource ▸ hprev.derives
  obtain ⟨u_p, rfl⟩ := prehandle_prefix_map_terminal hLin hpre
  -- Since `w.map terminal` has 0 nonterminals, `rule.2` has 0 nonterminals!
  have hnoNT : countNonterminals rule.2 = 0 := by
    have hc := congrArg countNonterminals htargetStep
    simp only [countNonterminals_append, countNonterminals_map_terminal] at hc
    omega
  obtain ⟨u_r, hrhs⟩ := eq_map_terminal_of_countNonterminals_zero hnoNT
  let u_pr := u_p ++ u_r
  have hwSplit : w = u_pr ++ s := by
    have hmap : w.map (symbol.terminal (N := G.augment.nt)) =
        (u_pr ++ s).map symbol.terminal := by
      simpa [u_pr, hrhs, List.map_append, List.append_assoc] using htargetStep
    exact List.map_injective_iff.mpr (fun _ _ heq => symbol.terminal.inj heq) hmap
  have hpre' : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (u_p.map symbol.terminal ++ [symbol.nonterminal (ruleAt G.augment ri).1] ++
        s.map symbol.terminal) := by
    simpa [hri'] using hpre
  have hpreload : (linMachine G k hk).toPDA.Reaches
      ⟨(linMachine G k hk).initial_state, w.map some ++ [none],
        [(linMachine G k hk).start_symbol]⟩
      (linPhase0Conf G k hk [] w) := by
    have hp := linPreloadFrom G k hk [] w (by simpa using hk)
    simpa [linMachine, linInitialControl, linPhase0Conf, observe_nil, scanKernel_nil,
      Buffered.stackRep_nil] using hp
  have hshifts : (linMachine G k hk).toPDA.Reaches
      (linPhase0Conf G k hk [] w)
      (linPhase0Conf G k hk u_pr s) := by
    rw [hwSplit]
    simpa using linMachine_shifts0 G k hk hLR (u := []) (x := u_pr) hpre'
      (by simp [u_pr, hri', hrhs])
  have hstate := stateReduction_of_prehandle G k hpre'
  obtain ⟨chosen, hchosen, hchosenRule⟩ :=
    reductionItem?_rule_eq_of_stateReduction G k hLR hstate
  have hscanEq : u_p.map symbol.terminal ++ (ruleAt G.augment ri).2 =
      u_pr.map symbol.terminal := by
    simp [u_pr, hri', hrhs]
  have hnotStart : chosen.rule ≠ startRuleIndex G := by
    intro hstartIdx
    have hrhsStart : (ruleAt G.augment chosen.rule).2 =
        [symbol.nonterminal (some G.initial : G.augment.nt)] := by
      rw [hstartIdx, ruleAt_startRuleIndex]
      rfl
    rw [hchosenRule, hri', hrhs] at hrhsStart
    have hmem : symbol.nonterminal (some G.initial : G.augment.nt) ∈
        (u_r.map (symbol.terminal (N := G.augment.nt))) := by
      rw [hrhsStart]
      exact List.mem_singleton_self _
    rcases List.mem_map.mp hmem with ⟨t, _, ht⟩
    cases ht
  have haction : tableAction G k
      (scanKernel G k (u_pr.map symbol.terminal))
      (observe k s) = .reduce chosen.rule := by
    rw [← hscanEq]
    exact (tableAction_reduce_iff G k _ _ _).2 ⟨chosen, hchosen, hnotStart, rfl⟩
  have hheadChosen : (ruleAt G.augment chosen.rule).1 = rule.1 := by
    rw [hchosenRule, hri']
  have hnotNone : rule.1 ≠ none := by
    intro hnone
    apply hnotStart
    apply augment_ruleIndex_eq_start_of_fst_eq_none G
    rw [hheadChosen, hnone]
  obtain ⟨Ztop, restTop, htopStack, _⟩ := Buffered.stackRep_top G k
    (u_pr.map (symbol.terminal (N := G.augment.nt)))
  have hepsRed : (linMachine G k hk).epsilon_transition
      (.parse0 (scanKernel G k (u_pr.map symbol.terminal)) (observe k s)) Ztop =
      some (.pop (Buffered.fullCursor G chosen.rule) (observe k s), [Ztop]) := by
    simp [linMachine, linEpsilonTransition, haction]
  have hstepRed : (linMachine G k hk).toPDA.Reaches₁
      (linPhase0Conf G k hk u_pr s)
      ⟨.pop (Buffered.fullCursor G chosen.rule) (observe k s),
        Buffered.unreadAfter k s,
        Buffered.stackRep G k (u_pr.map symbol.terminal)⟩ := by
    have hraw := epsilon_step_one (linMachine G k hk)
      (input := Buffered.unreadAfter k s) (stack := restTop) hepsRed
    rw [linPhase0Conf, htopStack]
    exact hraw
  obtain ⟨framesUr, hframesUrLen, hframesUrSome, hframesUrRep⟩ :=
    Buffered.stackRep_append_frames G k
      (u_p.map (symbol.terminal (N := G.augment.nt)))
      (u_r.map (symbol.terminal (N := G.augment.nt)))
  obtain ⟨Zp, restp, hupStack, hpTop⟩ := Buffered.stackRep_top G k
    (u_p.map (symbol.terminal (N := G.augment.nt)))
  have hfullStack : Buffered.stackRep G k
      (u_pr.map (symbol.terminal (N := G.augment.nt))) =
      framesUr ++ Zp :: restp := by
    change Buffered.stackRep G k ((u_p ++ u_r).map symbol.terminal) = framesUr ++ Zp :: restp
    rw [List.map_append, hframesUrRep, hupStack]
  have hremEq : framesUr.length = (Buffered.fullCursor G chosen.rule).remaining := by
    change framesUr.length = (ruleAt G.augment chosen.rule).2.length
    rw [hframesUrLen, hchosenRule, hri', hrhs]
  have hpop := linPopFrames G k hk (Buffered.fullCursor G chosen.rule)
    (observe k s) (Buffered.unreadAfter k s) framesUr Zp restp hremEq hframesUrSome
  have hnextKer : TopFrames.singleton G k
        (nextKernel G k (Buffered.kernelOfTop G k Zp) (symbol.nonterminal rule.1)) =
      linFrames G k u_p rule.1 [] (by simp) := by
    rw [hpTop]
    simp [linFrames, pushTerminalsOnFrames, nextKernel]
  have hpop' : (linMachine G k hk).toPDA.Reaches
      ⟨.pop (Buffered.fullCursor G chosen.rule) (observe k s),
        Buffered.unreadAfter k s,
        Buffered.stackRep G k (u_pr.map symbol.terminal)⟩
      (linPhase1Conf G k hk u_p rule.1 [] (by simp) s) := by
    rw [hfullStack]
    simpa [Buffered.fullCursor, Buffered.ReductionCursor.rule,
      hheadChosen, hnextKer, linPhase1Conf, hupStack] using hpop
  obtain ⟨finalStack, hfinish⟩ := linParsesBack1 G hLin k hk hLR hprev rfl
    (by simpa [List.append_assoc] using hsource) hnotNone
  exact ⟨.accept, by simp [linMachine], finalStack,
    hpreload.trans (hshifts.trans ((ReflTransGen.head hstepRed hpop').trans hfinish))⟩

public theorem linMachine_marked_correct (G : CF_grammar T) (hLin : G.IsLinear)
    (k : ℕ) (hk : 0 < k) (hLR : G.IsLRk k) (w : List T) :
    w.map some ++ [none] ∈ (linMachine G k hk).acceptsByFinalState ↔ w ∈ CF_language G :=
  ⟨linMachine_marked_sound G k hk w, linMachine_marked_complete G hLin k hk hLR⟩

end

end DeterministicLinear.LRToOneTurn

/-! ## Language-Level Compilation Theorem (`DetLinear → 1-Turn DPDA`) -/

section Compilation

variable {T : Type} [Fintype T]

/-- Every linear `CF_grammar` that is `IsLRk k` generates a `1`-turn DPDA language. -/
public theorem is_kTurnDPDA_one_of_isLinear_isLRk (G : CF_grammar T) (k : ℕ)
    (hLin : G.IsLinear) (hLR : G.IsLRk k) :
    is_kTurnDPDA 1 (CF_language G) := by
  have hLR' : G.IsLRk (k + 1) := CF_grammar.IsLRk.mono G (by omega) hLR
  exact is_kTurnDPDA_of_marked_machine (CF_language G)
    (DeterministicLinear.LRToOneTurn.linMachine G (k + 1) (by omega)).acceptsByFinalState
    (DeterministicLinear.LRToOneTurn.is_kTurnDPDA_one_linMachine G (k + 1) (by omega))
    (DeterministicLinear.LRToOneTurn.linMachine_marked_correct G hLin (k + 1) (by omega) hLR')

/-- Every `is_DetLinear_k k` language over a finite alphabet is accepted by a `1`-turn DPDA. -/
public theorem is_kTurnDPDA_one_of_is_DetLinear_k {k : ℕ} {L : Language T}
    (h : is_DetLinear_k k L) : is_kTurnDPDA 1 L := by
  obtain ⟨G, hLin, hLR, rfl⟩ := is_DetLinear_k_iff_via_cfg.mp h
  exact is_kTurnDPDA_one_of_isLinear_isLRk G k hLin hLR

/-- Every deterministic linear language over a finite alphabet is accepted by a `1`-turn DPDA. -/
public theorem is_kTurnDPDA_one_of_is_DetLinear {L : Language T}
    (h : is_DetLinear L) : is_kTurnDPDA 1 L := by
  obtain ⟨k, hk⟩ := h
  exact is_kTurnDPDA_one_of_is_DetLinear_k hk

end Compilation

end
