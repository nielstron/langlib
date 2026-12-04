module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteTurn.Core
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
@[expose]
public section

/-! # Syntactic Phase-Stamping of PDAs (`PDA.stampTurns`)

Given any `M : PDA Q T S` and turn bound `k : ℕ`, `M.stampTurns k` has state space
`Q × Fin (k + 1)` tracking the current phase index `t`:
- When `t.val % 2 = 0` (`up` phase), only moves of `M` pushing `|β| ≥ 1` are allowed.
- When `t.val % 2 = 1` (`down` phase), only moves of `M` pushing `|β| ≤ 1` are allowed.
- Whenever `t.val + 1 < k + 1`, an ε-transition increments `t` to `t + 1` while leaving
  the top stack symbol in place.

Every run of `M.stampTurns k` from initial phase `0` syntactically makes at most `k` turns
(`stampTurns_isSyntacticKTurn`), and its ordinary final-state (resp. empty-stack) language
equals `M.acceptsByFinalStateWithTurns k` (resp. `M.acceptsByEmptyStackWithTurns k`).
-/

namespace PDA

section StampTurns

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-- Whether a push list `β` is permitted in phase `t`: even phases allow `1 ≤ β.length`,
odd phases allow `β.length ≤ 1`. -/
public def allowedInPhase (t : ℕ) (β : List S) : Prop :=
  if t % 2 = 0 then 1 ≤ β.length else β.length ≤ 1

instance (t : ℕ) (β : List S) : Decidable (allowedInPhase t β) := by
  unfold allowedInPhase
  infer_instance

/-- Input-reading transitions for `M.stampTurns k`. -/
public def stampTurnsTrans (M : PDA Q T S) (k : ℕ)
    (qt : Q × Fin (k + 1)) (a : T) (Z : S) : Set ((Q × Fin (k + 1)) × List S) :=
  { pβ | (pβ.1.1, pβ.2) ∈ M.transition_fun qt.1 a Z ∧
         pβ.1.2 = qt.2 ∧
         allowedInPhase qt.2.val pβ.2 }

/-- ε-transitions for `M.stampTurns k` (phase-filtered `M` ε-moves plus phase increments). -/
public def stampTurnsEps (M : PDA Q T S) (k : ℕ)
    (qt : Q × Fin (k + 1)) (Z : S) : Set ((Q × Fin (k + 1)) × List S) :=
  { pβ | (pβ.1.1, pβ.2) ∈ M.transition_fun' qt.1 Z ∧
         pβ.1.2 = qt.2 ∧
         allowedInPhase qt.2.val pβ.2 } ∪
  (if h : qt.2.val + 1 < k + 1 then {((qt.1, ⟨qt.2.val + 1, h⟩), [Z])} else ∅)

/-- Syntactic `k`-turn phase-stamping of a PDA `M`. -/
public def stampTurns (M : PDA Q T S) (k : ℕ) : PDA (Q × Fin (k + 1)) T S where
  initial_state := (M.initial_state, ⟨0, Nat.zero_lt_succ k⟩)
  start_symbol := M.start_symbol
  final_states := { qt | qt.1 ∈ M.final_states }
  transition_fun := stampTurnsTrans M k
  transition_fun' := stampTurnsEps M k
  finite qt a Z := by
    refine ((M.finite qt.1 a Z).image (fun p : Q × List S => ((p.1, qt.2), p.2))).subset ?_
    rintro ⟨⟨p, t'⟩, β⟩ ⟨hmem, rfl, -⟩
    exact ⟨(p, β), hmem, rfl⟩
  finite' qt Z := by
    refine (((M.finite' qt.1 Z).image (fun p : Q × List S => ((p.1, qt.2), p.2))).subset ?_).union ?_
    · rintro ⟨⟨p, t'⟩, β⟩ ⟨hmem, rfl, -⟩
      exact ⟨(p, β), hmem, rfl⟩
    · split_ifs <;> exact Set.toFinite _

/-- Project a stamped configuration back to `M`. -/
public def unstampConf {M : PDA Q T S} {k : ℕ}
    (c : conf (M.stampTurns k)) : conf M :=
  ⟨c.state.1, c.input, c.stack⟩

/-- Lift a configuration of `M` into `M.stampTurns k` at phase `t`. -/
public def stampConf {M : PDA Q T S} {k : ℕ}
    (t : Fin (k + 1)) (c : conf M) : conf (M.stampTurns k) :=
  ⟨(c.state, t), c.input, c.stack⟩

/-- Characterize a single step of `M.stampTurns k`: either a phase-valid step of `M` at
the same phase `t`, or an ε-turn incrementing `t` to `t + 1` with unchanged stack/input. -/
public lemma stampTurns_reaches₁_cases {M : PDA Q T S} {k : ℕ}
    {c₁ c₂ : conf (M.stampTurns k)}
    (h : (M.stampTurns k).Reaches₁ c₁ c₂) :
    (c₂.state.2 = c₁.state.2 ∧
      M.Reaches₁ (unstampConf c₁) (unstampConf c₂) ∧
      (if c₁.state.2.val % 2 = 0 then c₁.stack.length ≤ c₂.stack.length
       else c₂.stack.length ≤ c₁.stack.length)) ∨
    (c₂.state.1 = c₁.state.1 ∧
      c₂.state.2.val = c₁.state.2.val + 1 ∧
      c₂.input = c₁.input ∧
      c₂.stack = c₁.stack) := by
  rcases c₁ with ⟨⟨q, t⟩, w₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at h
  · have hlen_allow : ∀ β : List S, allowedInPhase t.val β →
        (if t.val % 2 = 0 then (Z :: α).length ≤ (β ++ α).length
         else (β ++ α).length ≤ (Z :: α).length) := by
      intro β hall
      unfold allowedInPhase at hall
      by_cases hev : t.val % 2 = 0
      · simp only [hev, ↓reduceIte, List.length_cons, List.length_append] at hall ⊢
        omega
      · simp only [hev, ↓reduceIte, List.length_cons, List.length_append] at hall ⊢
        omega
    rcases reaches₁_push h with ⟨a, y, ⟨p₀, t₀⟩, β, rfl, rfl, ht⟩ | ⟨⟨p₀, t₀⟩, β, rfl, ht⟩
    · rcases ht with ⟨hm, rfl, hall⟩
      left
      refine ⟨rfl, ?_, hlen_allow β hall⟩
      simp only [Reaches₁, step, unstampConf, Set.mem_union]
      exact Or.inl ⟨p₀, β, hm, rfl⟩
    · rcases ht with ⟨hm, rfl, hall⟩ | hinc
      · left
        refine ⟨rfl, ?_, hlen_allow β hall⟩
        rcases w₁ with _ | ⟨a, y⟩
        · simp only [Reaches₁, step, unstampConf]
          exact ⟨p₀, β, hm, rfl⟩
        · simp only [Reaches₁, step, unstampConf, Set.mem_union]
          exact Or.inr ⟨p₀, β, hm, rfl⟩
      · split_ifs at hinc with hlt
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hinc
          rcases hinc with ⟨⟨rfl, rfl⟩, rfl⟩
          exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
        · exact False.elim hinc

/-- Multi-step backward and syntactic-turn theorem for `M.stampTurns k`:
any multi-step run in `M.stampTurns k` from `c₁` to `c₂` satisfies `c₁.state.2 ≤ c₂.state.2`,
is a `(c₂.t - c₁.t)`-turn run in `M.stampTurns k` itself, and projects to a `(c₂.t - c₁.t)`-turn
run in `M`. -/
public theorem stampTurns_reaches_to_withTurns {M : PDA Q T S} {k : ℕ}
    {c₁ c₂ : conf (M.stampTurns k)}
    (h : (M.stampTurns k).Reaches c₁ c₂) :
    c₁.state.2.val ≤ c₂.state.2.val ∧
    (M.stampTurns k).ReachesWithTurns
      (c₂.state.2.val - c₁.state.2.val) (decide (c₁.state.2.val % 2 = 0)) c₁ c₂ ∧
    M.ReachesWithTurns
      (c₂.state.2.val - c₁.state.2.val) (decide (c₁.state.2.val % 2 = 0))
      (unstampConf c₁) (unstampConf c₂) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      simp only [Nat.sub_self, le_refl, true_and]
      exact ⟨.refl, .refl⟩
  | @head a b hstep _ ih =>
      obtain ⟨hle_bc, hsyn_bc, hm_bc⟩ := ih
      rcases stampTurns_reaches₁_cases hstep with
        ⟨ht_eq, hm_step, hlen⟩ | ⟨hq_eq, ht_succ, hw_eq, hstk_eq⟩
      · rw [ht_eq] at hle_bc hsyn_bc hm_bc
        refine ⟨hle_bc, ?_, ?_⟩
        · by_cases hev : a.state.2.val % 2 = 0
          · simp only [hev, decide_true, ↓reduceIte] at hlen hsyn_bc ⊢
            exact .step_up hlen hstep hsyn_bc
          · simp only [hev, decide_false, ↓reduceIte] at hlen hsyn_bc ⊢
            exact .step_down hlen hstep hsyn_bc
        · by_cases hev : a.state.2.val % 2 = 0
          · simp only [hev, decide_true, ↓reduceIte] at hlen hm_bc ⊢
            exact .step_up (c₂ := unstampConf b) hlen hm_step hm_bc
          · simp only [hev, decide_false, ↓reduceIte] at hlen hm_bc ⊢
            exact .step_down (c₂ := unstampConf b) hlen hm_step hm_bc
      · have hle_ac : a.state.2.val ≤ c₂.state.2.val := by omega
        have hsub : c₂.state.2.val - a.state.2.val = (c₂.state.2.val - b.state.2.val) + 1 := by
          omega
        have hdec : decide (b.state.2.val % 2 = 0) = !(decide (a.state.2.val % 2 = 0)) := by
          rw [ht_succ]
          by_cases hev : a.state.2.val % 2 = 0
          · have hodd : (a.state.2.val + 1) % 2 ≠ 0 := by omega
            simp [hev, hodd]
          · have hev' : (a.state.2.val + 1) % 2 = 0 := by omega
            simp [hev, hev']
        have hunstamp_eq : unstampConf a = unstampConf b := by
          ext <;> simp [unstampConf, hq_eq, hw_eq, hstk_eq]
        rw [hsub]
        refine ⟨hle_ac, ?_, ?_⟩
        · rw [hdec] at hsyn_bc
          have hturn_bc : (M.stampTurns k).ReachesWithTurns
              ((c₂.state.2.val - b.state.2.val) + 1)
              (decide (a.state.2.val % 2 = 0)) b c₂ := .turn hsyn_bc
          by_cases hev : a.state.2.val % 2 = 0
          · simp only [hev, decide_true] at hturn_bc ⊢
            exact .step_up (by simp [hstk_eq]) hstep hturn_bc
          · simp only [hev, decide_false] at hturn_bc ⊢
            exact .step_down (by simp [hstk_eq]) hstep hturn_bc
        · rw [hunstamp_eq]
          rw [hdec] at hm_bc
          exact .turn hm_bc

/-- Every reachable run of `M.stampTurns k` makes at most `k` turns. -/
public theorem stampTurns_isSyntacticKTurn (M : PDA Q T S) (k : ℕ) :
    (M.stampTurns k).IsSyntacticKTurn k := by
  intro w c hreach
  obtain ⟨_, hsyn, _⟩ := stampTurns_reaches_to_withTurns hreach
  have hlt : c.state.2.val < k + 1 := c.state.2.isLt
  simpa [stampTurns] using hsyn.mono (by omega)

/-- Forward single-step lifting of a phase-valid `M` step into `M.stampTurns k`. -/
private lemma stampTurns_lift_step {M : PDA Q T S} {k : ℕ}
    (t : Fin (k + 1)) {c₁ c₂ : conf M}
    (hstep : M.Reaches₁ c₁ c₂)
    (hlen : if t.val % 2 = 0 then c₁.stack.length ≤ c₂.stack.length
            else c₂.stack.length ≤ c₁.stack.length) :
    (M.stampTurns k).Reaches₁ (stampConf t c₁) (stampConf t c₂) := by
  rcases c₁ with ⟨q, w₁, _ | ⟨Z, α⟩⟩
  · simp [Reaches₁, step] at hstep
  · have hall_of_len : ∀ β : List S, c₂.stack = β ++ α → allowedInPhase t.val β := by
      intro β hstk
      rw [hstk] at hlen
      unfold allowedInPhase
      by_cases hev : t.val % 2 = 0
      · simp only [hev, ↓reduceIte, List.length_cons, List.length_append] at hlen ⊢
        omega
      · simp only [hev, ↓reduceIte, List.length_cons, List.length_append] at hlen ⊢
        omega
    rcases reaches₁_push hstep with ⟨a, y, p, β, rfl, rfl, hm⟩ | ⟨p, β, rfl, hm⟩
    · have hall := hall_of_len β rfl
      simp only [Reaches₁, step, stampConf, stampTurns, stampTurnsTrans]
      exact Or.inl ⟨(p, t), β, ⟨hm, rfl, hall⟩, rfl⟩
    · have hall := hall_of_len β rfl
      rcases w₁ with _ | ⟨a, y⟩
      · simp only [Reaches₁, step, stampConf, stampTurns, stampTurnsEps]
        exact ⟨(p, t), β, Or.inl ⟨hm, rfl, hall⟩, rfl⟩
      · simp only [Reaches₁, step, stampConf, stampTurns, stampTurnsEps, Set.mem_union]
        exact Or.inr ⟨(p, t), β, Or.inl ⟨hm, rfl, hall⟩, rfl⟩

/-- Forward ε-turn step in `M.stampTurns k` when stack is non-empty and `t + 1 ≤ k`. -/
private lemma stampTurns_turn_step {M : PDA Q T S} {k : ℕ}
    (t : Fin (k + 1)) (hlt : t.val + 1 < k + 1) {c : conf M} (hstk : c.stack ≠ []) :
    (M.stampTurns k).Reaches₁ (stampConf t c) (stampConf ⟨t.val + 1, hlt⟩ c) := by
  rcases c with ⟨q, w, _ | ⟨Z, α⟩⟩
  · exact absurd rfl hstk
  · rcases w with _ | ⟨a, w'⟩
    · simp only [Reaches₁, step, stampConf, stampTurns, stampTurnsEps]
      refine ⟨(q, ⟨t.val + 1, hlt⟩), [Z], Or.inr ?_, rfl⟩
      simp [hlt]
    · simp only [Reaches₁, step, stampConf, stampTurns, stampTurnsEps, Set.mem_union]
      refine Or.inr ⟨(q, ⟨t.val + 1, hlt⟩), [Z], Or.inr ?_, rfl⟩
      simp [hlt]

/-- Forward multi-step simulation: any `m`-turn run in `M` starting in phase `up` lifts to
`M.stampTurns k` from any phase `t₁` matching `up` with `t₁ + m ≤ k`. -/
public theorem stampTurns_reaches_of_withTurns {M : PDA Q T S} {k m : ℕ} {up : Bool}
    {c₁ c₂ : conf M} (h : M.ReachesWithTurns m up c₁ c₂)
    (t₁ : Fin (k + 1)) (hph : decide (t₁.val % 2 = 0) = up) (hbud : t₁.val + m ≤ k) :
    ∃ t₂ : Fin (k + 1), t₁.val ≤ t₂.val ∧ t₂.val ≤ t₁.val + m ∧
      (M.stampTurns k).Reaches (stampConf t₁ c₁) (stampConf t₂ c₂) := by
  induction h generalizing t₁ with
  | refl =>
      exact ⟨t₁, le_rfl, by omega, Relation.ReflTransGen.refl⟩
  | step_up hlen hstep _ ih =>
      have hev : t₁.val % 2 = 0 := of_decide_eq_true hph
      have h1 : (M.stampTurns k).Reaches₁ (stampConf t₁ _) (stampConf t₁ _) :=
        stampTurns_lift_step t₁ hstep (by simp [hev, hlen])
      obtain ⟨t₂, hle₁, hle₂, hrest⟩ := ih t₁ hph hbud
      exact ⟨t₂, hle₁, hle₂, Relation.ReflTransGen.head h1 hrest⟩
  | step_down hlen hstep _ ih =>
      have hodd : t₁.val % 2 ≠ 0 := of_decide_eq_false hph
      have h1 : (M.stampTurns k).Reaches₁ (stampConf t₁ _) (stampConf t₁ _) :=
        stampTurns_lift_step t₁ hstep (by simp [hodd, hlen])
      obtain ⟨t₂, hle₁, hle₂, hrest⟩ := ih t₁ hph hbud
      exact ⟨t₂, hle₁, hle₂, Relation.ReflTransGen.head h1 hrest⟩
  | @turn m₀ up₀ a b hinner ih =>
      rcases ha : a.stack with _ | ⟨Z, α⟩
      · have hab : a = b := by
          rcases a with ⟨qa, wa, stka⟩
          rcases b with ⟨qb, wb, stkb⟩
          simp only at ha
          subst ha
          obtain ⟨rfl, rfl, rfl⟩ := reaches_on_empty_stack hinner.toReaches
          rfl
        subst hab
        exact ⟨t₁, le_rfl, by omega, Relation.ReflTransGen.refl⟩
      · have hlt : t₁.val + 1 < k + 1 := by omega
        let t₁' : Fin (k + 1) := ⟨t₁.val + 1, hlt⟩
        have ht₁'_val : t₁'.val = t₁.val + 1 := rfl
        have hph' : decide (t₁'.val % 2 = 0) = !up₀ := by
          rw [← hph, ht₁'_val]
          by_cases hev : t₁.val % 2 = 0
          · have hodd : (t₁.val + 1) % 2 ≠ 0 := by omega
            simp [hev, hodd]
          · have hev' : (t₁.val + 1) % 2 = 0 := by omega
            simp [hev, hev']
        have hturn1 : (M.stampTurns k).Reaches₁ (stampConf t₁ a) (stampConf t₁' a) :=
          stampTurns_turn_step t₁ hlt (by simp [ha])
        obtain ⟨t₂, hle₁, hle₂, hrest⟩ := ih t₁' hph' (by omega)
        exact ⟨t₂, by omega, by omega, Relation.ReflTransGen.head hturn1 hrest⟩

/-- Ordinary final-state acceptance of `M.stampTurns k` equals `k`-turn final-state
acceptance of `M`. -/
@[simp]
public theorem stampTurns_acceptsByFinalState (M : PDA Q T S) (k : ℕ) :
    (M.stampTurns k).acceptsByFinalState = M.acceptsByFinalStateWithTurns k := by
  ext w
  constructor
  · rintro ⟨⟨q, t⟩, hq, γ, hreach⟩
    obtain ⟨_, _, hm⟩ := stampTurns_reaches_to_withTurns hreach
    have hlt : t.val < k + 1 := t.isLt
    have hm' : M.ReachesWithTurns (t.val - 0) true
        ⟨M.initial_state, w, [M.start_symbol]⟩ ⟨q, [], γ⟩ := by
      simpa [stampTurns, unstampConf] using hm
    exact ⟨q, hq, γ, hm'.mono (by omega)⟩
  · rintro ⟨q, hq, γ, hm⟩
    let t₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨t₂, _, _, hreach⟩ :=
      stampTurns_reaches_of_withTurns hm t₀ rfl (by simp [t₀])
    exact ⟨(q, t₂), hq, γ, hreach⟩

/-- Ordinary empty-stack acceptance of `M.stampTurns k` equals `k`-turn empty-stack
acceptance of `M`. -/
@[simp]
public theorem stampTurns_acceptsByEmptyStack (M : PDA Q T S) (k : ℕ) :
    (M.stampTurns k).acceptsByEmptyStack = M.acceptsByEmptyStackWithTurns k := by
  ext w
  constructor
  · rintro ⟨⟨q, t⟩, hreach⟩
    obtain ⟨_, _, hm⟩ := stampTurns_reaches_to_withTurns hreach
    have hlt : t.val < k + 1 := t.isLt
    have hm' : M.ReachesWithTurns (t.val - 0) true
        ⟨M.initial_state, w, [M.start_symbol]⟩ ⟨q, [], []⟩ := by
      simpa [stampTurns, unstampConf] using hm
    exact ⟨q, hm'.mono (by omega)⟩
  · rintro ⟨q, hm⟩
    let t₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨t₂, _, _, hreach⟩ :=
      stampTurns_reaches_of_withTurns hm t₀ rfl (by simp [t₀])
    exact ⟨(q, t₂), hreach⟩

end StampTurns

end PDA

end
