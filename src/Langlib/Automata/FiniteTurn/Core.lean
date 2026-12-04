module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.Pushdown.Definition
@[expose]
public section

/-! # Core Definitions and Combinators for Finite-Turn PDAs

This file defines phase-tracked `k`-turn reachability `PDA.ReachesWithTurns`,
turn-bounded acceptance by final state and empty stack, syntactic `k`-turn
witnesses `PDA.IsSyntacticKTurn`, and the language classes `kTurnPDA.Class k`
and `FiniteTurnPDA.Class` (Ginsburg & Spanier, 1966).
-/

namespace PDA

section Phase

/-- The stack-height phase (`true` = non-decreasing / up, `false` = non-increasing / down)
reached after `k` phase flips starting from `up`. -/
public def phaseAfter (up : Bool) : ℕ → Bool
  | 0 => up
  | k + 1 => phaseAfter (!up) k

@[simp]
public theorem phaseAfter_zero (up : Bool) : phaseAfter up 0 = up := rfl

@[simp]
public theorem phaseAfter_succ (up : Bool) (k : ℕ) :
    phaseAfter up (k + 1) = phaseAfter (!up) k := rfl

public theorem phaseAfter_not (up : Bool) (k : ℕ) :
    phaseAfter (!up) k = !(phaseAfter up k) := by
  induction k generalizing up with
  | zero => rfl
  | succ k ih =>
      simp only [phaseAfter_succ, Bool.not_not]
      rw [ih up, Bool.not_not]

public theorem phaseAfter_succ_right (up : Bool) (k : ℕ) :
    phaseAfter up (k + 1) = !(phaseAfter up k) := by
  rw [phaseAfter_succ, phaseAfter_not]

public theorem phaseAfter_add (up : Bool) (k₁ k₂ : ℕ) :
    phaseAfter up (k₁ + k₂) = phaseAfter (phaseAfter up k₁) k₂ := by
  induction k₁ generalizing up with
  | zero => simp
  | succ k₁ ih =>
      rw [Nat.succ_add, phaseAfter_succ, phaseAfter_succ, ih]

public theorem phaseAfter_even (up : Bool) {k : ℕ} (hk : k % 2 = 0) :
    phaseAfter up k = up := by
  induction k using Nat.strong_induction_on generalizing up with
  | h k ih =>
      rcases k with _ | _ | k'
      · rfl
      · omega
      · simp only [phaseAfter_succ, Bool.not_not]
        exact ih k' (by omega) up (by omega)

public theorem phaseAfter_odd (up : Bool) {k : ℕ} (hk : k % 2 = 1) :
    phaseAfter up k = !up := by
  rcases k with _ | k'
  · omega
  · rw [phaseAfter_succ]
    exact phaseAfter_even (!up) (by omega)

end Phase

section Reachability

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Phase-tracked `k`-turn reachability for a PDA `pda`.
`pda.ReachesWithTurns k up c₁ c₂` holds when `c₂` is reachable from `c₁` making at most
`k` phase turns, starting in stack-height phase `up` (`true` = non-decreasing,
`false` = non-increasing). -/
public inductive ReachesWithTurns (pda : PDA Q T S) :
    ℕ → Bool → conf pda → conf pda → Prop where
  | refl {k : ℕ} {up : Bool} {c : conf pda} :
      ReachesWithTurns pda k up c c
  | step_up {k : ℕ} {c₁ c₂ c₃ : conf pda} :
      c₁.stack.length ≤ c₂.stack.length →
      pda.Reaches₁ c₁ c₂ →
      ReachesWithTurns pda k true c₂ c₃ →
      ReachesWithTurns pda k true c₁ c₃
  | step_down {k : ℕ} {c₁ c₂ c₃ : conf pda} :
      c₂.stack.length ≤ c₁.stack.length →
      pda.Reaches₁ c₁ c₂ →
      ReachesWithTurns pda k false c₂ c₃ →
      ReachesWithTurns pda k false c₁ c₃
  | turn {k : ℕ} {up : Bool} {c₁ c₂ : conf pda} :
      ReachesWithTurns pda k (!up) c₁ c₂ →
      ReachesWithTurns pda (k + 1) up c₁ c₂

variable {pda : PDA Q T S}

/-- Monotonicity of `ReachesWithTurns` in the turn bound `k`. -/
public theorem ReachesWithTurns.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {up : Bool}
    {c₁ c₂ : conf pda} (h : pda.ReachesWithTurns k₁ up c₁ c₂) :
    pda.ReachesWithTurns k₂ up c₁ c₂ := by
  induction h generalizing k₂ with
  | refl => exact .refl
  | step_up hlen hstep _ ih => exact .step_up hlen hstep (ih hk)
  | step_down hlen hstep _ ih => exact .step_down hlen hstep (ih hk)
  | @turn k₀ up₀ a b _ ih =>
      rcases k₂ with _ | k₂'
      · omega
      · exact .turn (ih (by omega))

/-- Prepending `k₁` zero-step phase flips shifts `phaseAfter up k₁` back to `up`. -/
public theorem ReachesWithTurns.of_phaseAfter (k₁ : ℕ) {k₂ : ℕ} {up : Bool}
    {c₁ c₂ : conf pda} (h : pda.ReachesWithTurns k₂ (phaseAfter up k₁) c₁ c₂) :
    pda.ReachesWithTurns (k₁ + k₂) up c₁ c₂ := by
  induction k₁ generalizing up with
  | zero => simpa using h
  | succ k₁ ih =>
      rw [Nat.succ_add]
      exact .turn (ih (by simpa [phaseAfter_succ] using h))

/-- Transitivity of `ReachesWithTurns` when the second segment starts in the
matching endpoint phase `phaseAfter up k₁`. -/
public theorem ReachesWithTurns.trans {k₁ k₂ : ℕ} {up : Bool} {c₁ c₂ c₃ : conf pda}
    (h₁ : pda.ReachesWithTurns k₁ up c₁ c₂)
    (h₂ : pda.ReachesWithTurns k₂ (phaseAfter up k₁) c₂ c₃) :
    pda.ReachesWithTurns (k₁ + k₂) up c₁ c₃ := by
  induction h₁ with
  | @refl k₀ up₀ c =>
      exact ReachesWithTurns.of_phaseAfter k₀ h₂
  | step_up hlen hstep _ ih =>
      exact .step_up hlen hstep (ih h₂)
  | step_down hlen hstep _ ih =>
      exact .step_down hlen hstep (ih h₂)
  | @turn k₀ up₀ a b _ ih =>
      rw [Nat.succ_add]
      exact .turn (ih (by simpa [phaseAfter_succ] using h₂))

/-- Transitivity when the first segment makes `0` turns. -/
public theorem ReachesWithTurns.trans_zero {k : ℕ} {up : Bool} {c₁ c₂ c₃ : conf pda}
    (h₁ : pda.ReachesWithTurns 0 up c₁ c₂)
    (h₂ : pda.ReachesWithTurns k up c₂ c₃) :
    pda.ReachesWithTurns k up c₁ c₃ := by
  simpa using h₁.trans h₂

/-- General transitivity of `ReachesWithTurns` for arbitrary phases, paying at most
one extra turn at the junction. -/
public theorem ReachesWithTurns.trans_any {k₁ k₂ : ℕ} {up₁ up₂ : Bool} {c₁ c₂ c₃ : conf pda}
    (h₁ : pda.ReachesWithTurns k₁ up₁ c₁ c₂)
    (h₂ : pda.ReachesWithTurns k₂ up₂ c₂ c₃) :
    pda.ReachesWithTurns (k₁ + k₂ + 1) up₁ c₁ c₃ := by
  by_cases hph : up₂ = phaseAfter up₁ k₁
  · subst hph
    exact (h₁.trans h₂).mono (by omega)
  · have hph' : up₂ = phaseAfter up₁ (k₁ + 1) := by
      rw [phaseAfter_succ_right]
      rcases h1 : up₂ <;> rcases h2 : phaseAfter up₁ k₁ <;> simp_all
    have h₁' : pda.ReachesWithTurns (k₁ + 1) up₁ c₁ c₂ := h₁.mono (by omega)
    rw [hph'] at h₂
    simpa [Nat.add_right_comm, Nat.add_assoc] using h₁'.trans h₂

/-- Every turn-bounded reachability implies ordinary PDA reachability. -/
public theorem ReachesWithTurns.toReaches {k : ℕ} {up : Bool} {c₁ c₂ : conf pda}
    (h : pda.ReachesWithTurns k up c₁ c₂) : pda.Reaches c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step_up _ hstep _ ih => exact Relation.ReflTransGen.head hstep ih
  | step_down _ hstep _ ih => exact Relation.ReflTransGen.head hstep ih
  | turn _ ih => exact ih

/-- Ordinary PDA reachability holds iff `k`-turn reachability holds for some `k`. -/
public theorem reaches_iff_exists_reachesWithTurns {c₁ c₂ : conf pda} :
    pda.Reaches c₁ c₂ ↔ ∃ k : ℕ, pda.ReachesWithTurns k true c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl⟩
    | @head a b hstep _ ih =>
        obtain ⟨k, hk⟩ := ih
        by_cases hle : a.stack.length ≤ b.stack.length
        · exact ⟨k, .step_up hle hstep hk⟩
        · have hge : b.stack.length ≤ a.stack.length := by omega
          exact ⟨k + 2, .turn (.step_down hge hstep (.turn hk))⟩
  · rintro ⟨k, hk⟩
    exact hk.toReaches

/-- Single-step stack-suffix preservation (`Reaches₁`). -/
public theorem Reaches₁.appendStack {c₁ c₂ : conf pda} (γ : List S)
    (h : pda.Reaches₁ c₁ c₂) :
    pda.Reaches₁ (c₁.appendStack γ) (c₂.appendStack γ) := by
  rcases c₁ with ⟨q, w₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at h
  · rcases reaches₁_push h with ⟨a, y, p', β, rfl, rfl, ht⟩ | ⟨p', β, rfl, ht⟩
    · simp only [Reaches₁, step, conf.appendStack, List.cons_append, Set.mem_union]
      exact Or.inl ⟨p', β, ht, by simp [List.append_assoc]⟩
    · rcases w₁ with _ | ⟨a, y⟩
      · simp only [Reaches₁, step, conf.appendStack, List.cons_append]
        exact ⟨p', β, ht, by simp [List.append_assoc]⟩
      · simp only [Reaches₁, step, conf.appendStack, List.cons_append, Set.mem_union]
        exact Or.inr ⟨p', β, ht, by simp [List.append_assoc]⟩

/-- `ReachesWithTurns` is preserved under appending a stack suffix below the stack. -/
public theorem ReachesWithTurns.appendStack {k : ℕ} {up : Bool} {c₁ c₂ : conf pda}
    (γ : List S) (h : pda.ReachesWithTurns k up c₁ c₂) :
    pda.ReachesWithTurns k up (c₁.appendStack γ) (c₂.appendStack γ) := by
  induction h with
  | refl => exact .refl
  | @step_up k₀ a b c hlen hstep _ ih =>
      refine .step_up (c₂ := b.appendStack γ) ?_ (hstep.appendStack γ) ih
      simp only [List.length_append]
      omega
  | @step_down k₀ a b c hlen hstep _ ih =>
      refine .step_down (c₂ := b.appendStack γ) ?_ (hstep.appendStack γ) ih
      simp only [List.length_append]
      omega
  | turn _ ih => exact .turn ih

/-- Single-step unconsumed-input preservation (`Reaches₁`). -/
public theorem Reaches₁.appendInput {c₁ c₂ : conf pda} (x : List T)
    (h : pda.Reaches₁ c₁ c₂) :
    pda.Reaches₁ (c₁.appendInput x) (c₂.appendInput x) :=
  reaches₁_iff_reachesIn_one.mpr ((unconsumed_input_one x).mp
    (reaches₁_iff_reachesIn_one.mp h))

/-- `ReachesWithTurns` is preserved under appending unconsumed input. -/
public theorem ReachesWithTurns.appendInput {k : ℕ} {up : Bool} {c₁ c₂ : conf pda}
    (x : List T) (h : pda.ReachesWithTurns k up c₁ c₂) :
    pda.ReachesWithTurns k up (c₁.appendInput x) (c₂.appendInput x) := by
  induction h with
  | refl => exact .refl
  | @step_up k₀ a b c hlen hstep _ ih =>
      exact .step_up (c₂ := b.appendInput x) hlen (hstep.appendInput x) ih
  | @step_down k₀ a b c hlen hstep _ ih =>
      exact .step_down (c₂ := b.appendInput x) hlen (hstep.appendInput x) ih
  | turn _ ih => exact .turn ih

/-- In a `0`-turn `up` run, stack height never decreases. -/
public theorem reachesWithTurns_zero_true_length_le {c₁ c₂ : conf pda}
    (h : pda.ReachesWithTurns 0 true c₁ c₂) :
    c₁.stack.length ≤ c₂.stack.length := by
  generalize hk : (0 : ℕ) = k at h
  generalize hup : true = up at h
  induction h with
  | refl => exact le_rfl
  | step_up hlen _ _ ih => exact le_trans hlen (ih hk rfl)
  | step_down => cases hup
  | turn => omega

/-- In a `0`-turn `down` run, stack height never increases. -/
public theorem reachesWithTurns_zero_false_length_le {c₁ c₂ : conf pda}
    (h : pda.ReachesWithTurns 0 false c₁ c₂) :
    c₂.stack.length ≤ c₁.stack.length := by
  generalize hk : (0 : ℕ) = k at h
  generalize hup : false = up at h
  induction h with
  | refl => exact le_rfl
  | step_up => cases hup
  | step_down hlen _ _ ih => exact le_trans (ih hk rfl) hlen
  | turn => omega

/-- Language accepted by final state in at most `k` turns (starting in `up = true`). -/
public def acceptsByFinalStateWithTurns (pda : PDA Q T S) (k : ℕ) : Language T :=
  { w : List T | ∃ q ∈ pda.final_states, ∃ γ : List S,
      pda.ReachesWithTurns k true ⟨pda.initial_state, w, [pda.start_symbol]⟩ ⟨q, [], γ⟩ }

/-- Language accepted by empty stack in at most `k` turns (starting in `up = true`). -/
public def acceptsByEmptyStackWithTurns (pda : PDA Q T S) (k : ℕ) : Language T :=
  { w : List T | ∃ q : Q,
      pda.ReachesWithTurns k true ⟨pda.initial_state, w, [pda.start_symbol]⟩ ⟨q, [], []⟩ }

/-- No word can be accepted by empty stack in `0` turns, because the initial stack has
length `1` and `0`-turn `up` runs never decrease stack height. -/
@[simp]
public theorem acceptsByEmptyStackWithTurns_zero (pda : PDA Q T S) :
    pda.acceptsByEmptyStackWithTurns 0 = 0 := by
  ext w
  constructor
  · rintro ⟨q, h⟩
    have hlen := reachesWithTurns_zero_true_length_le h
    simp at hlen
  · intro hw
    exact False.elim hw

/-- A PDA is **syntactically `k`-turn** if every configuration reachable from its initial
configuration on any input is reachable in at most `k` turns. -/
public def IsSyntacticKTurn (pda : PDA Q T S) (k : ℕ) : Prop :=
  ∀ (w : List T) (c : conf pda),
    pda.Reaches ⟨pda.initial_state, w, [pda.start_symbol]⟩ c →
    pda.ReachesWithTurns k true ⟨pda.initial_state, w, [pda.start_symbol]⟩ c

/-- For a syntactically `k`-turn PDA, ordinary final-state acceptance equals
`k`-turn final-state acceptance. -/
public theorem IsSyntacticKTurn.acceptsByFinalState_eq {pda : PDA Q T S} {k : ℕ}
    (hsyn : pda.IsSyntacticKTurn k) :
    pda.acceptsByFinalState = pda.acceptsByFinalStateWithTurns k := by
  ext w
  constructor
  · rintro ⟨q, hq, γ, hr⟩
    exact ⟨q, hq, γ, hsyn w _ hr⟩
  · rintro ⟨q, hq, γ, hr⟩
    exact ⟨q, hq, γ, hr.toReaches⟩

/-- For a syntactically `k`-turn PDA, ordinary empty-stack acceptance equals
`k`-turn empty-stack acceptance. -/
public theorem IsSyntacticKTurn.acceptsByEmptyStack_eq {pda : PDA Q T S} {k : ℕ}
    (hsyn : pda.IsSyntacticKTurn k) :
    pda.acceptsByEmptyStack = pda.acceptsByEmptyStackWithTurns k := by
  ext w
  constructor
  · rintro ⟨q, hr⟩
    exact ⟨q, hsyn w _ hr⟩
  · rintro ⟨q, hr⟩
    exact ⟨q, hr.toReaches⟩

end Reachability

end PDA

section Classes

variable {T : Type} [Fintype T]

/-- A language over a finite alphabet is recognized by a **`k`-turn PDA** (via final-state
acceptance in at most `k` turns). -/
public def is_kTurnPDA (k : ℕ) (L : Language T) : Prop :=
  ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S),
    ∃ M : PDA Q T S, M.acceptsByFinalStateWithTurns k = L

/-- Empty-stack variant of `k`-turn PDA recognizability. -/
public def is_kTurnPDA_emptyStack (k : ℕ) (L : Language T) : Prop :=
  ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S),
    ∃ M : PDA Q T S, M.acceptsByEmptyStackWithTurns k = L

/-- Namespace for `k`-turn PDA language classes. -/
public def kTurnPDA.Class (k : ℕ) : Set (Language T) :=
  Set.ofPred (is_kTurnPDA k)

/-- Empty-stack class for `k`-turn PDAs. -/
public def kTurnPDA.EmptyStackClass (k : ℕ) : Set (Language T) :=
  Set.ofPred (is_kTurnPDA_emptyStack k)

/-- A language over a finite alphabet is recognized by a **finite-turn PDA** if it is
recognized by a `k`-turn PDA for some `k : ℕ`. -/
public def is_FiniteTurnPDA (L : Language T) : Prop :=
  ∃ k : ℕ, is_kTurnPDA k L

/-- The class of finite-turn PDA languages. -/
public def FiniteTurnPDA.Class : Set (Language T) :=
  Set.ofPred is_FiniteTurnPDA

end Classes

end
