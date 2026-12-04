module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.DeterministicLinear.Definition
public import Langlib.Automata.DeterministicFiniteTurn.Definition
import Langlib.Grammars.LR.Equivalence.DPDAToLR.PredictiveUniqueness
import Langlib.Grammars.LR.Rightmost
import Langlib.Grammars.ContextFree.Toolbox
import Mathlib.Data.Set.Finite.List

@[expose]
public section

/-! # `1`-Turn DPDAs Compile to Linear `LR(1)` Grammars

Given a `1`-turn DPDA language `L`, phase-stamping (`M := M₀.stampTurns 1`) yields an equivalent
DPDA with states `Q₀ × Fin 2` whose transitions:
- in Phase `0`: either stay in Phase `0` with `1 ≤ |β|` or move to Phase `1` with `β = []`;
- in Phase `1`: stay in Phase `1` with `|β| ≤ 1`.

Passing to the first-final empty-stack PDA `EPDA M₀ := DPDA_to_LR.emptyStackPDA (M₀.stampTurns 1)`,
we construct the **right-peeling linear characteristic grammar**
`peelGrammar M₀ := productiveGrammar (rawPeelGrammar M₀)`:
1. Every production right-hand side contains at most one nonterminal (`IsLinear`).
2. `CF_language (peelGrammar M₀) = M₀.acceptsByFinalStateWithTurns 1`.
3. Every reachable prehandle prefix is terminal-only, deterministic Phase-`0` runs synchronize on
   common prefixes, `firstFinal_no_return_through_final` rules out productive Phase-`0` `ε`-cycles,
   and `firstFinal_no_final_to_final_epsilon` makes `1`-symbol lookahead determine every productive
   first move to `Sum.inr 1` (`IsLRk 1`).
-/

open Language PDA Relation

namespace DeterministicLinear.OneTurnToLR

/-! ## Generic Sentential Form & Augmentation Helpers -/

section GenericHelpers

variable {T : Type}

private def countNT {A N : Type} (s : List (symbol A N)) : ℕ :=
  (s.filter fun x => match x with | .nonterminal _ => true | .terminal _ => false).length

private theorem countNT_append {A N : Type} (s₁ s₂ : List (symbol A N)) :
    countNT (s₁ ++ s₂) = countNT s₁ + countNT s₂ := by
  simp [countNT, List.filter_append]

private theorem countNT_map_terminal {A N : Type} (w : List A) :
    countNT (w.map (symbol.terminal (N := N))) = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp]
private theorem countNT_nil {A N : Type} : countNT ([] : List (symbol A N)) = 0 := rfl

@[simp]
private theorem countNT_cons_nonterminal {A N : Type} (X : N) (rest : List (symbol A N)) :
    countNT (symbol.nonterminal X :: rest) = countNT rest + 1 := by
  simp [countNT]

@[simp]
private theorem countNT_cons_terminal {A N : Type} (a : A) (rest : List (symbol A N)) :
    countNT (symbol.terminal a :: rest) = countNT rest := by
  simp [countNT]

private theorem countNT_nonterminal {A N : Type} (X : N) :
    countNT ([symbol.nonterminal X] : List (symbol A N)) = 1 := rfl

private theorem list_append_cancel_left {α : Type} {u a b : List α} (h : u ++ a = u ++ b) :
    a = b := by
  simpa using h

private theorem eq_map_terminal_of_countNT_zero {A N : Type}
    {s : List (symbol A N)} (h : countNT s = 0) :
    ∃ w : List A, s = w.map symbol.terminal := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      cases x with
      | terminal t =>
          obtain ⟨w, hw⟩ := ih h
          exact ⟨t :: w, congrArg (List.cons (symbol.terminal t)) hw⟩
      | nonterminal _ =>
          simp [countNT] at h

private theorem linear_output_countNT_le_one {N : Type} {s : List (symbol T N)}
    (h : linear_output s) : countNT s ≤ 1 := by
  rcases h with hterm | ⟨u, B, v, rfl⟩
  · have hzero : countNT s = 0 := by
      induction s with
      | nil => rfl
      | cons x xs ih =>
          rcases hterm x List.mem_cons_self with ⟨t, rfl⟩
          exact ih fun y hy => hterm y (List.mem_cons_of_mem _ hy)
    omega
  · simp only [countNT_append, countNT_nonterminal, countNT_map_terminal]
    omega

private theorem map_terminal_nt_split_unique {N : Type}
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
          exact ⟨rfl, h.1, List.map_injective_iff.mpr (fun _ _ heq => symbol.terminal.inj heq) h.2⟩
      | cons b u₂ => simp at h
  | cons a u₁ ih =>
      cases u₂ with
      | nil => simp at h
      | cons b u₂ =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, symbol.terminal.injEq] at h
          obtain ⟨rfl, htail⟩ := h
          obtain ⟨hu, hAB, hv⟩ := ih htail
          exact ⟨congrArg (List.cons a) hu, hAB, hv⟩

private theorem derivesRightmost_countNT_le_one {G : CF_grammar T} (hLin : G.IsLinear)
    {s : List (symbol T G.nt)}
    (h : G.DerivesRightmost [symbol.nonterminal G.initial] s) :
    countNT s ≤ 1 := by
  induction h with
  | refl => simp [countNT]
  | tail _ hstep ih =>
      rcases hstep with ⟨r, hr, p, la, rfl, rfl⟩
      simp only [countNT_append, countNT_nonterminal, countNT_map_terminal] at ih ⊢
      have hrCount := linear_output_countNT_le_one (hLin r hr)
      omega

private theorem option_toList_injective {A : Type} {x y : Option A}
    (h : x.toList = y.toList) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem lrLookahead_one_eq_iff_take_one {s y : List T} :
    CF_grammar.lrLookahead 1 s = CF_grammar.lrLookahead 1 y ↔ s.take 1 = y.take 1 := by
  unfold CF_grammar.lrLookahead
  cases s with
  | nil =>
      cases y with
      | nil => simp
      | cons b ys => simp
  | cons a xs =>
      cases y with
      | nil => simp
      | cons b ys => simp

private theorem take_one_append_of_take_one {a s y : List T} (h : s.take 1 = y.take 1) :
    (a ++ s).take 1 = (a ++ y).take 1 := by
  cases a with
  | nil => simpa using h
  | cons c cs => simp

/-! ### Lifting `CoreIsLRk` to `IsLRk` When `G.initial` Is Never Reintroduced -/

private theorem producesRightmost_avoids {G : CF_grammar T} {A : G.nt}
    (hrhs : ∀ r ∈ G.rules, symbol.nonterminal A ∉ r.2)
    {u v : List (symbol T G.nt)} (hu : symbol.nonterminal A ∉ u)
    (h : G.ProducesRightmost u v) : symbol.nonterminal A ∉ v := by
  rcases h with ⟨r, hr, p, s, hsource, htarget⟩
  rw [htarget]
  intro hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (hp | hr') | hs
  · apply hu; rw [hsource]; simp [hp]
  · exact hrhs r hr hr'
  · simp at hs

private theorem producesRightmost_avoids_initial {G : CF_grammar T}
    (hrhs : ∀ r ∈ G.rules, symbol.nonterminal G.initial ∉ r.2)
    {v : List (symbol T G.nt)}
    (h : G.ProducesRightmost [symbol.nonterminal G.initial] v) :
    symbol.nonterminal G.initial ∉ v := by
  rcases h with ⟨r, hr, p, s, hsource, htarget⟩
  have hlen := congrArg List.length hsource
  simp only [List.length_singleton, List.length_append, List.length_map] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  rw [htarget, hp, hs]
  simpa using hrhs r hr

private theorem derivesRightmost_initial_or_avoids {G : CF_grammar T}
    (hrhs : ∀ r ∈ G.rules, symbol.nonterminal G.initial ∉ r.2)
    {v : List (symbol T G.nt)}
    (h : G.DerivesRightmost [symbol.nonterminal G.initial] v) :
    v = [symbol.nonterminal G.initial] ∨ symbol.nonterminal G.initial ∉ v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      right
      rcases ih with hstill | hav
      · rw [hstill] at hstep
        exact producesRightmost_avoids_initial hrhs hstep
      · exact producesRightmost_avoids hrhs hav hstep

private theorem augment_rule_rhs_avoids (G : CF_grammar T)
    (r : G.augment.nt × List (symbol T G.augment.nt))
    (hr : r ∈ G.augment.rules) :
    symbol.nonterminal G.augment.initial ∉ r.2 := by
  rcases List.mem_cons.mp hr with rfl | hmapped
  · change symbol.nonterminal none ∉ [symbol.nonterminal (some G.initial)]
    intro hmem
    cases symbol.nonterminal.inj (List.mem_singleton.mp hmem)
  · rcases List.mem_map.mp hmapped with ⟨r₀, _, hr₀⟩
    rw [← hr₀]
    change symbol.nonterminal none ∉ CF_grammar.augmentString r₀.2
    intro hmem
    simp only [CF_grammar.augmentString, List.mem_map] at hmem
    rcases hmem with ⟨a, _, ha⟩
    cases a <;> simp [CF_grammar.augmentSymbol] at ha

private theorem augmentString_project_of_avoids (G : CF_grammar T)
    {w : List (symbol T G.augment.nt)}
    (hw : symbol.nonterminal G.augment.initial ∉ w) :
    CF_grammar.augmentString (G.projectAugmentString w) = w := by
  change symbol.nonterminal none ∉ w at hw
  induction w with
  | nil => rfl
  | cons a w ih =>
      have ha : a ≠ symbol.nonterminal none := fun heq => hw (heq ▸ List.mem_cons_self)
      have htail : symbol.nonterminal none ∉ w := fun hm => hw (List.mem_cons_of_mem a hm)
      cases a with
      | terminal t =>
          change symbol.terminal t :: CF_grammar.augmentString (G.projectAugmentString w) =
            symbol.terminal t :: w
          rw [ih htail]
          rfl
      | nonterminal A =>
          cases A with
          | none => exact False.elim (ha rfl)
          | some A =>
              change symbol.nonterminal (some A) ::
                  CF_grammar.augmentString (G.projectAugmentString w) =
                symbol.nonterminal (some A) :: w
              rw [ih htail]

private theorem post_avoids_initial {G : CF_grammar T}
    (havoids : ∀ r ∈ G.rules, symbol.nonterminal G.initial ∉ r.2)
    {r : G.nt × List (symbol T G.nt)} (hr : r ∈ G.rules)
    {p : List (symbol T G.nt)} {s : List T}
    (hderive : G.DerivesRightmost [symbol.nonterminal G.initial]
      (p ++ [symbol.nonterminal r.1] ++ s.map symbol.terminal)) :
    symbol.nonterminal G.initial ∉ (p ++ r.2 ++ s.map symbol.terminal) := by
  rcases derivesRightmost_initial_or_avoids havoids hderive with hstill | hfree
  · have hlen := congrArg List.length hstill
    simp only [List.length_append, List.length_singleton, List.length_map] at hlen
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hp, hs]
    simpa using havoids r hr
  · intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (hp | hr') | hs
    · exact hfree (by simp [hp])
    · exact havoids r hr hr'
    · simp at hs

private def projAug (G : CF_grammar T) (w : List (symbol T G.augment.nt)) :
    List (symbol T G.nt) :=
  G.projectAugmentString w

private theorem projAug_append (G : CF_grammar T)
    (u v : List (symbol T G.augment.nt)) :
    projAug G (u ++ v) = projAug G u ++ projAug G v := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (G.projectAugmentSymbol a :: ·) ih

private theorem projAug_map_terminal (G : CF_grammar T) (s : List T) :
    projAug G (s.map (symbol.terminal (N := G.augment.nt))) = s.map symbol.terminal := by
  induction s with
  | nil => rfl
  | cons t s ih => exact congrArg (symbol.terminal t :: ·) ih

private theorem project_triple (G : CF_grammar T)
    (p mid : List (symbol T G.augment.nt)) (s : List T) :
    projAug G (p ++ mid ++ s.map (symbol.terminal (N := G.augment.nt))) =
      projAug G p ++ projAug G mid ++ s.map symbol.terminal := by
  rw [projAug_append, projAug_append, projAug_map_terminal]

private theorem project_aug_lhs {G : CF_grammar T} {r : G.augment.nt × List (symbol T G.augment.nt)}
    {R : G.nt × List (symbol T G.nt)} (hr : CF_grammar.augmentRule R = r) :
    projAug G ([symbol.nonterminal r.1] : List (symbol T G.augment.nt)) =
      [symbol.nonterminal R.1] := by
  rw [← hr]
  rfl

private theorem project_aug_rhs {G : CF_grammar T} {r : G.augment.nt × List (symbol T G.augment.nt)}
    {R : G.nt × List (symbol T G.nt)} (hr : CF_grammar.augmentRule R = r) :
    projAug G r.2 = R.2 := by
  rw [← hr]
  exact G.projectAugmentString_augmentString R.2

private theorem project_start_rhs {G : CF_grammar T}
    {r : G.augment.nt × List (symbol T G.augment.nt)} (hr : r = G.augmentStartRule) :
    projAug G r.2 = [symbol.nonterminal G.initial] := by
  rw [hr]
  rfl

private theorem derivesRightmost_projAug {G : CF_grammar T}
    {r : G.augment.nt × List (symbol T G.augment.nt)}
    {R : G.nt × List (symbol T G.nt)} (hr : CF_grammar.augmentRule R = r)
    {p : List (symbol T G.augment.nt)} {s : List T}
    (hd : G.augment.DerivesRightmost [symbol.nonterminal G.augment.initial]
      (p ++ [symbol.nonterminal r.1] ++ s.map symbol.terminal)) :
    G.DerivesRightmost [symbol.nonterminal G.initial]
      (projAug G p ++ [symbol.nonterminal R.1] ++ s.map symbol.terminal) := by
  have h := G.derivesRightmost_project_augment hd
  change G.DerivesRightmost [symbol.nonterminal G.initial]
    (projAug G (p ++ [symbol.nonterminal r.1] ++ s.map symbol.terminal)) at h
  rwa [project_triple G p [symbol.nonterminal r.1] s, project_aug_lhs hr] at h

private theorem isLRk_of_coreIsLRk_of_avoids_initial {G : CF_grammar T} {k : ℕ}
    (havoids : ∀ r ∈ G.rules, symbol.nonterminal G.initial ∉ r.2)
    (hcore : G.CoreIsLRk k) : G.IsLRk k := by
  change G.augment.CoreIsLRk k
  intro r₁ r₂ hr₁ hr₂ p₁ p₂ s₁ s₂ y hd₁ hd₂ hform hlook
  have hmem₁ : r₁ = G.augmentStartRule ∨ r₁ ∈ G.rules.map CF_grammar.augmentRule :=
    List.mem_cons.mp hr₁
  have hmem₂ : r₂ = G.augmentStartRule ∨ r₂ ∈ G.rules.map CF_grammar.augmentRule :=
    List.mem_cons.mp hr₂
  rcases hmem₁ with hstart₁ | hmapped₁ <;>
    rcases hmem₂ with hstart₂ | hmapped₂
  · have hp₁ : p₁ = [] := by
      rcases derivesRightmost_initial_or_avoids (augment_rule_rhs_avoids G) hd₁ with hstill | hfree
      · have hlen := congrArg List.length hstill
        simp only [List.length_append, List.length_singleton, List.length_map] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      · exfalso
        apply hfree
        have hr₁1 : r₁.1 = G.augment.initial := by rw [hstart₁]; rfl
        rw [hr₁1]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hp₂ : p₂ = [] := by
      rcases derivesRightmost_initial_or_avoids (augment_rule_rhs_avoids G) hd₂ with hstill | hfree
      · have hlen := congrArg List.length hstill
        simp only [List.length_append, List.length_singleton, List.length_map] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      · exfalso
        apply hfree
        have hr₂1 : r₂.1 = G.augment.initial := by rw [hstart₂]; rfl
        rw [hr₂1]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    exact ⟨hp₁.trans hp₂.symm, hstart₁.trans hstart₂.symm⟩
  · rcases List.mem_map.mp hmapped₂ with ⟨R₂, hR₂, hR₂eq⟩
    exfalso
    have hd₂' := derivesRightmost_projAug hR₂eq hd₂
    have hpostFree := post_avoids_initial havoids hR₂ hd₂'
    have hproject := congrArg (projAug G) hform
    rw [project_triple G p₂ r₂.2 s₂, project_aug_rhs hR₂eq,
      project_triple G p₁ r₁.2 y, project_start_rhs hstart₁] at hproject
    apply hpostFree
    rw [hproject]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · rcases List.mem_map.mp hmapped₁ with ⟨R₁, hR₁, hR₁eq⟩
    exfalso
    have hd₁' := derivesRightmost_projAug hR₁eq hd₁
    have hpostFree := post_avoids_initial havoids hR₁ hd₁'
    have hproject := congrArg (projAug G) hform
    rw [project_triple G p₂ r₂.2 s₂, project_start_rhs hstart₂,
      project_triple G p₁ r₁.2 y, project_aug_rhs hR₁eq] at hproject
    have hmem : symbol.nonterminal G.initial ∈
        projAug G p₁ ++ R₁.2 ++ y.map symbol.terminal := by
      rw [← hproject]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    rcases List.mem_append.mp hmem with hbase | hterm
    · exact hpostFree (List.mem_append_left _ hbase)
    · simp at hterm
  · rcases List.mem_map.mp hmapped₁ with ⟨R₁, hR₁, hR₁eq⟩
    rcases List.mem_map.mp hmapped₂ with ⟨R₂, hR₂, hR₂eq⟩
    have hd₁' := derivesRightmost_projAug hR₁eq hd₁
    have hd₂' := derivesRightmost_projAug hR₂eq hd₂
    have hform' :
        projAug G p₂ ++ R₂.2 ++ s₂.map symbol.terminal =
          projAug G p₁ ++ R₁.2 ++ y.map symbol.terminal := by
      have h := congrArg (projAug G) hform
      rwa [project_triple G p₂ r₂.2 s₂, project_aug_rhs hR₂eq,
        project_triple G p₁ r₁.2 y, project_aug_rhs hR₁eq] at h
    have hsame := hcore R₁ R₂ hR₁ hR₂
      (projAug G p₁) (projAug G p₂) s₁ s₂ y hd₁' hd₂' hform' hlook
    have hp₁Free : symbol.nonterminal G.augment.initial ∉ p₁ := by
      rcases derivesRightmost_initial_or_avoids (augment_rule_rhs_avoids G) hd₁ with hstill | hav
      · exfalso
        have hm : symbol.nonterminal (T := T) r₁.1 ∈
            ([symbol.nonterminal G.augment.initial] : List (symbol T G.augment.nt)) := by
          rw [← hstill]
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have heq := symbol.nonterminal.inj (List.mem_singleton.mp hm)
        rw [← hR₁eq] at heq
        change some R₁.1 = none at heq
        cases heq
      · exact fun hm => hav (List.mem_append_left _ (List.mem_append_left _ hm))
    have hp₂Free : symbol.nonterminal G.augment.initial ∉ p₂ := by
      rcases derivesRightmost_initial_or_avoids (augment_rule_rhs_avoids G) hd₂ with hstill | hav
      · exfalso
        have hm : symbol.nonterminal (T := T) r₂.1 ∈
            ([symbol.nonterminal G.augment.initial] : List (symbol T G.augment.nt)) := by
          rw [← hstill]
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have heq := symbol.nonterminal.inj (List.mem_singleton.mp hm)
        rw [← hR₂eq] at heq
        change some R₂.1 = none at heq
        cases heq
      · exact fun hm => hav (List.mem_append_left _ (List.mem_append_left _ hm))
    have hpEq : p₁ = p₂ := by
      rw [← augmentString_project_of_avoids G hp₁Free,
        ← augmentString_project_of_avoids G hp₂Free]
      exact congrArg CF_grammar.augmentString hsame.1
    exact ⟨hpEq, hR₁eq.symm.trans ((congrArg CF_grammar.augmentRule hsame.2).trans hR₂eq)⟩

end GenericHelpers

/-! ## Phase Structure of `EPDA M₀` -/

noncomputable section

variable {Q₀ T S : Type} [Fintype Q₀] [Fintype T] [Fintype S]

/-- Phase-stamped `1`-turn DPDA associated with `M₀`. -/
public abbrev Stamped (M₀ : DPDA Q₀ T S) : DPDA (Q₀ × Fin 2) T S :=
  M₀.stampTurns 1

/-- Normalized empty-stack PDA associated with `M₀.stampTurns 1`. -/
public abbrev EPDA (M₀ : DPDA Q₀ T S) :
    PDA (((Q₀ × Fin 2) × Bool) ⊕ Fin 2) T (Option S) :=
  DPDA_to_LR.emptyStackPDA (Stamped M₀)

public abbrev EState1 (M₀ : DPDA Q₀ T S) := DPDA_to_LR.EState (Stamped M₀)
public abbrev EStack1 (M₀ : DPDA Q₀ T S) := DPDA_to_LR.EStack (Stamped M₀)

/-- Boolean classification of states of `EPDA M₀` into Phase `0` (`false`) and Phase `1` / drain
(`true`). -/
public def isDownState {Q : Type} : (((Q × Fin 2) × Bool) ⊕ Fin 2) → Bool
  | Sum.inr i => decide (i.val ≠ 0)
  | Sum.inl ((_, t), _) => decide (t.val = 1)

@[simp]
private theorem isDownState_inr_zero {Q : Type} :
    isDownState (Q := Q) (Sum.inr 0) = false := rfl

@[simp]
private theorem isDownState_inr_one {Q : Type} :
    isDownState (Q := Q) (Sum.inr 1) = true := rfl

/-- Unified single-move relation on a PDA labelled by `Option T` (`some a` = read `a`,
`none` = `ε`-move). -/
public def HasPDAStep {Q A Γ : Type} [Fintype Q] [Fintype A] [Fintype Γ]
    (P : PDA Q A Γ) (q : Q) (tok : Option A) (Z : Γ) (p : Q) (β : List Γ) : Prop :=
  match tok with
  | some a => (p, β) ∈ P.transition_fun q a Z
  | none => (p, β) ∈ P.transition_fun' q Z

private theorem hasPDAStep_to_reaches₁ {Q A Γ : Type} [Fintype Q] [Fintype A] [Fintype Γ]
    {P : PDA Q A Γ} {q p : Q} {tok : Option A} {Z : Γ} {β rest : List Γ} {w : List A}
    (h : HasPDAStep P q tok Z p β) :
    P.Reaches₁ ⟨q, tok.toList ++ w, Z :: rest⟩ ⟨p, w, β ++ rest⟩ := by
  cases tok with
  | some a =>
      exact Or.inl ⟨p, β, h, rfl⟩
  | none =>
      cases w with
      | nil => exact ⟨p, β, h, rfl⟩
      | cons b ws => exact Or.inr ⟨p, β, h, rfl⟩

private theorem reaches₁_to_hasPDAStep {Q A Γ : Type} [Fintype Q] [Fintype A] [Fintype Γ]
    {P : PDA Q A Γ} {q : Q} {input : List A} {Z : Γ} {rest : List Γ} {c : PDA.conf P}
    (h : P.Reaches₁ ⟨q, input, Z :: rest⟩ c) :
    ∃ tok w' p β, input = tok.toList ++ w' ∧ c = ⟨p, w', β ++ rest⟩ ∧
      HasPDAStep P q tok Z p β := by
  rcases PDA.reaches₁_push h with ⟨a, y, p, β, rfl, rfl, ht⟩ | ⟨p, β, rfl, ht⟩
  · exact ⟨some a, y, p, β, rfl, rfl, ht⟩
  · exact ⟨none, input, p, β, rfl, rfl, ht⟩

/-- Natural-number upper bound on the length of any stack push in `EPDA M₀`. -/
public def maxPush1 (M₀ : DPDA Q₀ T S) : ℕ :=
  let M := Stamped M₀
  max 2 (Finset.univ.sup fun (qZ : (Q₀ × Fin 2) × S) =>
    max
      (match M.epsilon_transition qZ.1 qZ.2 with | some (_, β) => β.length | none => 0)
      (Finset.univ.sup fun a : T =>
        match M.transition qZ.1 a qZ.2 with | some (_, β) => β.length | none => 0))

private theorem maxPush1_ge_two (M₀ : DPDA Q₀ T S) : 2 ≤ maxPush1 M₀ :=
  Nat.le_max_left 2 _

private theorem stamped_transition_bound (M₀ : DPDA Q₀ T S)
    {qt pt : Q₀ × Fin 2} {Z : S} {β : List S}
    (h : (∃ a, (Stamped M₀).transition qt a Z = some (pt, β)) ∨
      (Stamped M₀).epsilon_transition qt Z = some (pt, β)) :
    β.length ≤ maxPush1 M₀ ∧
      ((qt.2.val = 0 ∧ pt.2.val = 0 ∧ 1 ≤ β.length) ∨
        (qt.2.val = 0 ∧ pt.2.val = 1 ∧ β = []) ∨
        (qt.2.val = 1 ∧ pt.2.val = 1 ∧ β.length ≤ 1)) := by
  have hbound : β.length ≤ maxPush1 M₀ := by
    unfold maxPush1
    refine le_trans ?_ (Nat.le_max_right 2 _)
    have hmem : (qt, Z) ∈ (Finset.univ : Finset ((Q₀ × Fin 2) × S)) := Finset.mem_univ _
    refine le_trans ?_ (Finset.le_sup (f := fun (qZ : (Q₀ × Fin 2) × S) =>
      max
        (match (Stamped M₀).epsilon_transition qZ.1 qZ.2 with | some (_, β) => β.length | none => 0)
        (Finset.univ.sup fun a : T =>
          match (Stamped M₀).transition qZ.1 a qZ.2 with | some (_, β) => β.length | none => 0)) hmem)
    rcases h with ⟨a, htr⟩ | hε
    · refine le_trans ?_ (Nat.le_max_right _ _)
      have ha : a ∈ (Finset.univ : Finset T) := Finset.mem_univ a
      have hsup := Finset.le_sup (f := fun x : T =>
        match (Stamped M₀).transition qt x Z with | some (_, β) => β.length | none => 0) ha
      simpa [htr] using hsup
    · refine le_trans ?_ (Nat.le_max_left _ _)
      simp [hε]
  refine ⟨hbound, ?_⟩
  have hstamp : ∃ p₀ β₀, DPDA.stampOut 1 qt.2 (p₀, β₀) = some (pt, β) := by
    rcases h with ⟨a, htr⟩ | hε
    · simp only [Stamped, DPDA.stampTurns, Option.bind_eq_some_iff] at htr
      rcases htr with ⟨⟨p₀, β₀⟩, _, hs⟩
      exact ⟨p₀, β₀, hs⟩
    · simp only [Stamped, DPDA.stampTurns, Option.bind_eq_some_iff] at hε
      rcases hε with ⟨⟨p₀, β₀⟩, _, hs⟩
      exact ⟨p₀, β₀, hs⟩
  rcases hstamp with ⟨p₀, β₀, hs⟩
  unfold DPDA.stampOut at hs
  have ht2 := qt.2.isLt
  have hcases : qt.2.val = 0 ∨ qt.2.val = 1 := by omega
  rcases hcases with ht0 | ht1
  · cases hfit : DPDA.fitsPhase qt.2.val β₀ with
    | true =>
        rw [hfit, if_pos rfl] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        rw [ht0] at hfit
        have hlen : 1 ≤ β₀.length := by simpa [DPDA.fitsPhase] using hfit
        exact Or.inl ⟨ht0, ht0, hlen⟩
    | false =>
        have hlt : qt.2.val + 1 < 2 := by omega
        rw [hfit] at hs
        simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Option.some.injEq,
          Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        rw [ht0] at hfit
        have hzero : β₀.length = 0 := by
          have hn : ¬ 1 ≤ β₀.length := by simpa [DPDA.fitsPhase] using hfit
          omega
        exact Or.inr (Or.inl ⟨ht0, by simp [ht0], List.length_eq_zero_iff.mp hzero⟩)
  · cases hfit : DPDA.fitsPhase qt.2.val β₀ with
    | true =>
        rw [hfit, if_pos rfl] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        rw [ht1] at hfit
        have h10 : ((1 : ℕ) == 0) = false := rfl
        have hlen : β₀.length ≤ 1 := by
          unfold DPDA.fitsPhase at hfit
          simpa [h10] using hfit
        exact Or.inr (Or.inr ⟨ht1, ht1, hlen⟩)
    | false =>
        have hnlt : ¬ qt.2.val + 1 < 2 := by omega
        simp [hfit, hnlt] at hs

private theorem epda_step_structure (M₀ : DPDA Q₀ T S)
    {q p : EState1 M₀} {tok : Option T} {Z : EStack1 M₀} {β : List (EStack1 M₀)}
    (h : HasPDAStep (EPDA M₀) q tok Z p β) :
    p ≠ Sum.inr 0 ∧ β.length ≤ maxPush1 M₀ ∧
      (if isDownState q = false then
        (isDownState p = false ∧ 1 ≤ β.length) ∨ (isDownState p = true ∧ β = [])
      else
        isDownState p = true ∧ β.length ≤ 1) := by
  classical
  cases tok with
  | some a =>
      cases q with
      | inr i =>
          simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
            PDA_FS_to_ES_trans] at h
      | inl qb =>
          cases Z with
          | none =>
              simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                PDA_FS_to_ES_trans] at h
          | some z =>
              change (p, β) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                (Sum.inl out.1, out.2.map some)) ''
                  (Stamped M₀).firstFinal.toPDA.transition_fun qb a z at h
              rcases h with ⟨⟨ptb, β₀⟩, hout, heq⟩
              rcases heq with ⟨rfl, rfl⟩
              have hM : (Stamped M₀).transition qb.1 a z = some (ptb.1, β₀) := by
                simp only [DPDA.firstFinal] at hout
                cases hm : (Stamped M₀).transition qb.1 a z with
                | none => simp [hm] at hout
                | some outM =>
                    rcases outM with ⟨pm, βm⟩
                    simp [hm] at hout
                    rcases hout with ⟨⟨rfl, _⟩, rfl⟩
                    rfl
              obtain ⟨hbnd, hph⟩ := stamped_transition_bound M₀ (Or.inl ⟨a, hM⟩)
              refine ⟨by simp, by simpa using hbnd, ?_⟩
              rcases hph with ⟨h0, h0', hge⟩ | ⟨h0, h1, rfl⟩ | ⟨h1, h1', hle⟩
              · simp [isDownState, h0, h0', hge]
              · simp [isDownState, h0, h1]
              · simp [isDownState, h1, h1', hle]
  | none =>
      have hinr1_ne : (Sum.inr 1 : EState1 M₀) ≠ Sum.inr 0 := by
        intro heq
        injection heq with h'
        exact absurd (congrArg Fin.val h') (by decide)
      cases q with
      | inr i =>
          rcases i with ⟨iv, hiv⟩
          have hiv' : iv = 0 ∨ iv = 1 := by omega
          rcases hiv' with rfl | rfl
          · cases Z with
            | none =>
                simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                  PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨by simp, ?_, ?_⟩
                · simpa using maxPush1_ge_two M₀
                · simp [isDownState, DPDA.firstFinal, Stamped, DPDA.stampTurns]
            | some z =>
                simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                  PDA_FS_to_ES_eps] at h
          · simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
              PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hinr1_ne, by simp, by simp [isDownState]⟩
      | inl qb =>
          cases Z with
          | none =>
              change (p, β) ∈ (if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                {(Sum.inr 1, [])} else ∅) at h
              split_ifs at h with hfin
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨hinr1_ne, by simp, ?_⟩
                cases isDownState (Sum.inl qb) <;> simp
              · simp at h
          | some z =>
              change (p, β) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                (Sum.inl out.1, out.2.map some)) ''
                  (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                  {(Sum.inr 1, [])} else ∅) at h
              rcases h with hsim | hdrain
              · rcases hsim with ⟨⟨ptb, β₀⟩, hout, heq⟩
                rcases heq with ⟨rfl, rfl⟩
                have hM : (Stamped M₀).epsilon_transition qb.1 z = some (ptb.1, β₀) := by
                  simp only [DPDA.firstFinal] at hout
                  cases hm : (Stamped M₀).epsilon_transition qb.1 z with
                  | none => simp [hm] at hout
                  | some outM =>
                      rcases outM with ⟨pm, βm⟩
                      simp [hm] at hout
                      rcases hout with ⟨⟨rfl, _⟩, rfl⟩
                      rfl
                obtain ⟨hbnd, hph⟩ := stamped_transition_bound M₀ (Or.inr hM)
                refine ⟨by simp, by simpa using hbnd, ?_⟩
                rcases hph with ⟨h0, h0', hge⟩ | ⟨h0, h1, rfl⟩ | ⟨h1, h1', hle⟩
                · simp [isDownState, h0, h0', hge]
                · simp [isDownState, h0, h1]
                · simp [isDownState, h1, h1', hle]
              · split_ifs at hdrain with hfin
                · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hdrain
                  rcases hdrain with ⟨rfl, rfl⟩
                  refine ⟨hinr1_ne, by simp, ?_⟩
                  cases isDownState (Sum.inl qb) <;> simp
                · simp at hdrain

private theorem reaches_nonempty_to_empty_isDown (M₀ : DPDA Q₀ T S)
    {q p : EState1 M₀} {w : List T} {γ : List (EStack1 M₀)} (hγ : γ ≠ [])
    (hreach : (EPDA M₀).Reaches ⟨q, w, γ⟩ ⟨p, [], []⟩) :
    isDownState p = true := by
  have hInv : ∀ c : PDA.conf (EPDA M₀), (EPDA M₀).Reaches ⟨q, w, γ⟩ c →
      (isDownState c.state = false ∧ c.stack ≠ []) ∨ isDownState c.state = true := by
    intro c hc
    induction hc with
    | refl =>
        cases hq : isDownState q
        · exact Or.inl ⟨rfl, hγ⟩
        · exact Or.inr rfl
    | @tail d e _ hstep ih =>
        rcases d with ⟨ds, din, dstk⟩
        cases dstk with
        | nil => simp [PDA.Reaches₁, PDA.step] at hstep
        | cons Z rest =>
            obtain ⟨tok, w', es, β, _, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
            obtain ⟨_, _, hph⟩ := epda_step_structure M₀ hs
            rcases ih with ⟨hds, _⟩ | hds
            · simp only [hds, ↓reduceIte] at hph
              rcases hph with ⟨hes, hlen⟩ | ⟨hes, _⟩
              · left
                refine ⟨hes, ?_⟩
                intro hnil
                have : (β ++ rest).length = 0 := congrArg List.length hnil
                simp only [List.length_append] at this
                omega
              · exact Or.inr hes
            · simp only [hds, Bool.true_eq_false, ↓reduceIte] at hph
              exact Or.inr hph.1
  rcases hInv ⟨p, [], []⟩ hreach with ⟨_, hne⟩ | hp
  · exact False.elim (hne rfl)
  · exact hp

private theorem epda_accept_state_eq_inr_one (M₀ : DPDA Q₀ T S)
    {w : List T} {p : EState1 M₀}
    (hreach : (EPDA M₀).Reaches ⟨Sum.inr 0, w, [none]⟩ ⟨p, [], []⟩) :
    p = Sum.inr 1 := by
  classical
  have hInv : ∀ c : PDA.conf (EPDA M₀), (EPDA M₀).Reaches ⟨Sum.inr 0, w, [none]⟩ c →
      (c.state = Sum.inr 0 ∧ c.stack = [none]) ∨
      (∃ (qb : (Q₀ × Fin 2) × Bool) (ms : List S),
        c.state = Sum.inl qb ∧ c.stack = ms.map some ++ [none]) ∨
      c.state = Sum.inr 1 := by
    intro c hc
    induction hc with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | @tail d e _ hstep ih =>
        rcases d with ⟨ds, din, dstk⟩
        rcases ih with ⟨hds, hstk⟩ | ⟨qb, ms, hds, hstk⟩ | hds
        · simp only at hds hstk; subst ds; subst dstk
          obtain ⟨tok, w', es, β, _, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
          cases tok with
          | some a =>
              simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                PDA_FS_to_ES_trans] at hs
          | none =>
              simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨_, [_], rfl, rfl⟩)
        · simp only at hds hstk; subst ds; subst dstk
          cases ms with
          | nil =>
              simp only [List.map_nil, List.nil_append] at hstep
              obtain ⟨tok, w', es, β, _, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
              cases tok with
              | some a =>
                  simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                    PDA_FS_to_ES_trans] at hs
              | none =>
                  change (es, β) ∈ (if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                    {(Sum.inr 1, [])} else ∅) at hs
                  split_ifs at hs
                  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
                    exact Or.inr (Or.inr hs.1)
                  · simp at hs
          | cons z ms =>
              simp only [List.map_cons, List.cons_append] at hstep
              obtain ⟨tok, w', es, β, _, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
              cases tok with
              | some a =>
                  change (es, β) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun qb a z at hs
                  rcases hs with ⟨⟨ptb, β₀⟩, _, rfl, rfl⟩
                  exact Or.inr (Or.inl ⟨ptb, β₀ ++ ms, rfl, by simp [List.map_append]⟩)
              | none =>
                  change (es, β) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                    if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                      {(Sum.inr 1, [])} else ∅) at hs
                  rcases hs with ⟨⟨ptb, β₀⟩, _, rfl, rfl⟩ | hdrain
                  · exact Or.inr (Or.inl ⟨ptb, β₀ ++ ms, rfl, by simp [List.map_append]⟩)
                  · split_ifs at hdrain
                    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hdrain
                      exact Or.inr (Or.inr hdrain.1)
                    · simp at hdrain
        · simp only at hds; subst ds
          cases dstk with
          | nil => simp [PDA.Reaches₁, PDA.step] at hstep
          | cons Z rest =>
              obtain ⟨tok, w', es, β, _, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
              cases tok with
              | some a =>
                  simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                    PDA_FS_to_ES_trans] at hs
              | none =>
                  simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                    PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs
                  exact Or.inr (Or.inr hs.1)
  rcases hInv ⟨p, [], []⟩ hreach with ⟨_, hbad⟩ | ⟨_, _, _, hbad⟩ | hp
  · simp at hbad
  · simp at hbad
  · exact hp

/-! ## Right-Peeling Linear Grammar Construction -/

/-- Nonempty stack segments of length at most `maxPush1 M₀` tracked in Phase `1`. -/
public abbrev BoundedStack (M₀ : DPDA Q₀ T S) :=
  { l : List (EStack1 M₀) // 1 ≤ l.length ∧ l.length ≤ maxPush1 M₀ }

public noncomputable instance instFintypeBoundedStack (M₀ : DPDA Q₀ T S) :
    Fintype (BoundedStack M₀) := by
  classical
  let raw := Σ m : Fin (maxPush1 M₀), Fin (m.val + 1) → EStack1 M₀
  letI : Fintype raw := Sigma.instFintype
  let f : raw → BoundedStack M₀ := fun x =>
    ⟨List.ofFn x.2, ⟨by simp, by rw [List.length_ofFn]; exact Nat.succ_le_of_lt x.1.isLt⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨l, h1, hB⟩
    let m₀ : Fin (maxPush1 M₀) := ⟨l.length - 1, by omega⟩
    have hm₀ : m₀.val + 1 = l.length := by dsimp [m₀]; omega
    refine ⟨⟨m₀, fun i => l[i.val]'(by have := i.isLt; omega)⟩, ?_⟩
    apply Subtype.ext
    apply List.ext_getElem
    · simp [f, hm₀]
    · intro i hi₁ hi₂
      dsimp only [f]
      rw [List.getElem_ofFn]
  exact Fintype.ofSurjective f hf

/-- Nonterminals of the right-peeling linear grammar for `M₀`. -/
public inductive PeelNT (M₀ : DPDA Q₀ T S) where
  | start : PeelNT M₀
  | upPair (q : EState1 M₀) (Z : EStack1 M₀) (p : EState1 M₀) : PeelNT M₀
  | peel (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (r : EState1 M₀) (δ : BoundedStack M₀) : PeelNT M₀

public noncomputable instance instFintypePeelNT (M₀ : DPDA Q₀ T S) : Fintype (PeelNT M₀) := by
  classical
  let sumType := Unit ⊕ (EState1 M₀ × EStack1 M₀ × EState1 M₀) ⊕
    (EState1 M₀ × EStack1 M₀ × Option T × EState1 M₀ × BoundedStack M₀)
  haveI : Fintype sumType := inferInstance
  refine Fintype.ofEquiv sumType
    { toFun := fun x => match x with
        | Sum.inl () => .start
        | Sum.inr (Sum.inl (q, Z, p)) => .upPair q Z p
        | Sum.inr (Sum.inr (q₀, Z₀, tok, r, δ)) => .peel q₀ Z₀ tok r δ
      invFun := fun nt => match nt with
        | .start => Sum.inl ()
        | .upPair q Z p => Sum.inr (Sum.inl (q, Z, p))
        | .peel q₀ Z₀ tok r δ => Sum.inr (Sum.inr (q₀, Z₀, tok, r, δ))
      left_inv := by rintro (_ | ⟨q, Z, p⟩ | ⟨q₀, Z₀, tok, r, δ⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Terminal list corresponding to `Option T` (`none ↦ []`, `some a ↦ [terminal a]`). -/
public def tokTerms {N : Type} (tok : Option T) : List (symbol T N) :=
  tok.toList.map symbol.terminal

omit [Fintype T] in
@[simp]
private theorem length_tokTerms_le_one {N : Type} (tok : Option T) :
    (tokTerms (N := N) tok).length ≤ 1 := by
  cases tok <;> simp [tokTerms]

/-- Production rules of `rawPeelGrammar M₀`. -/
public inductive IsRawPeelRule (M₀ : DPDA Q₀ T S) :
    PeelNT M₀ × List (symbol T (PeelNT M₀)) → Prop where
  | rStart :
      IsRawPeelRule M₀ (.start, [symbol.nonterminal (.upPair (Sum.inr 0) none (Sum.inr 1))])
  | rPop (q : EState1 M₀) (Z : EStack1 M₀) (tok : Option T) (p : EState1 M₀)
      (hq : isDownState q = false) (hp : isDownState p = true)
      (hstep : HasPDAStep (EPDA M₀) q tok Z p []) :
      IsRawPeelRule M₀ (.upPair q Z p, tokTerms tok)
  | rStay (q : EState1 M₀) (Z : EStack1 M₀) (tok : Option T)
      (q' : EState1 M₀) (Y₁ : EStack1 M₀) (p : EState1 M₀)
      (hq : isDownState q = false) (hq' : isDownState q' = false) (hp : isDownState p = true)
      (hstep : HasPDAStep (EPDA M₀) q tok Z q' [Y₁]) :
      IsRawPeelRule M₀ (.upPair q Z p, tokTerms tok ++ [symbol.nonterminal (.upPair q' Y₁ p)])
  | rEnterPeel (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (q' : EState1 M₀) (Y₁ : EStack1 M₀) (r₁ : EState1 M₀) (δ : BoundedStack M₀)
      (hq₀ : isDownState q₀ = false) (hq' : isDownState q' = false) (hr₁ : isDownState r₁ = true)
      (hstep : HasPDAStep (EPDA M₀) q₀ tok Z₀ q' (Y₁ :: δ.val)) :
      IsRawPeelRule M₀ (.peel q₀ Z₀ tok r₁ δ,
        tokTerms tok ++ [symbol.nonterminal (.upPair q' Y₁ r₁)])
  | rStepPeel (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (r r' : EState1 M₀) (δ δ' : BoundedStack M₀)
      (W : EStack1 M₀) (rest β₂ : List (EStack1 M₀)) (tok₂ : Option T)
      (hq₀ : isDownState q₀ = false) (hr : isDownState r = true) (hr' : isDownState r' = true)
      (hδ : δ.val = W :: rest) (hδ' : δ'.val = β₂ ++ rest)
      (hstep : HasPDAStep (EPDA M₀) r tok₂ W r' β₂) :
      IsRawPeelRule M₀ (.peel q₀ Z₀ tok r' δ',
        [symbol.nonterminal (.peel q₀ Z₀ tok r δ)] ++ tokTerms tok₂)
  | rExitPeel (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (r r' : EState1 M₀) (δ : BoundedStack M₀)
      (W : EStack1 M₀) (tok₂ : Option T)
      (hq₀ : isDownState q₀ = false) (hr : isDownState r = true) (hr' : isDownState r' = true)
      (hδ : δ.val = [W])
      (hstep : HasPDAStep (EPDA M₀) r tok₂ W r' []) :
      IsRawPeelRule M₀ (.upPair q₀ Z₀ r',
        [symbol.nonterminal (.peel q₀ Z₀ tok r δ)] ++ tokTerms tok₂)

private theorem isRawPeelRule_rhs_length_le_two {M₀ : DPDA Q₀ T S}
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} (hr : IsRawPeelRule M₀ r) :
    r.2.length ≤ 2 := by
  cases hr with
  | rStart => simp
  | rPop _ _ tok _ _ _ _ => exact le_trans (length_tokTerms_le_one tok) (by omega)
  | rStay _ _ tok _ _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_singleton]
      have := length_tokTerms_le_one (N := PeelNT M₀) tok
      omega
  | rEnterPeel _ _ tok _ _ _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_singleton]
      have := length_tokTerms_le_one (N := PeelNT M₀) tok
      omega
  | rStepPeel _ _ _ _ _ _ _ _ _ _ tok₂ _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_singleton]
      have := length_tokTerms_le_one (N := PeelNT M₀) tok₂
      omega
  | rExitPeel _ _ _ _ _ _ _ tok₂ _ _ _ _ _ =>
      simp only [List.length_append, List.length_singleton]
      have := length_tokTerms_le_one (N := PeelNT M₀) tok₂
      omega

public theorem isRawPeelRule_finite (M₀ : DPDA Q₀ T S) :
    { r : PeelNT M₀ × List (symbol T (PeelNT M₀)) | IsRawPeelRule M₀ r }.Finite := by
  classical
  have : Finite (symbol T (PeelNT M₀)) := by
    let eqv : (T ⊕ PeelNT M₀) ≃ symbol T (PeelNT M₀) :=
      { toFun := fun x => match x with | Sum.inl t => .terminal t | Sum.inr n => .nonterminal n
        invFun := fun s => match s with | .terminal t => Sum.inl t | .nonterminal n => Sum.inr n
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro (_ | _) <;> rfl }
    exact Finite.of_equiv (T ⊕ PeelNT M₀) eqv
  refine (Set.finite_univ.prod (List.finite_length_le (symbol T (PeelNT M₀)) 2)).subset ?_
  intro r hr
  exact ⟨trivial, isRawPeelRule_rhs_length_le_two hr⟩

/-- Rule list of `rawPeelGrammar M₀` (opaque `def` so `@[reducible]` on the grammar only unfolds
`.nt` and `.initial` without unfolding `toFinset.toList`). -/
public noncomputable def rawPeelRules (M₀ : DPDA Q₀ T S) :
    List (PeelNT M₀ × List (symbol T (PeelNT M₀))) :=
  (isRawPeelRule_finite M₀).toFinset.toList

/-- Raw right-peeling linear grammar before filtering unproductive rules. -/
@[reducible]
public noncomputable def rawPeelGrammar (M₀ : DPDA Q₀ T S) : CF_grammar T where
  nt := PeelNT M₀
  initial := .start
  rules := rawPeelRules M₀

@[simp]
private theorem mem_rawPeelGrammar_rules {M₀ : DPDA Q₀ T S}
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} :
    r ∈ (rawPeelGrammar M₀).rules ↔ IsRawPeelRule M₀ r := by
  change r ∈ rawPeelRules M₀ ↔ IsRawPeelRule M₀ r
  unfold rawPeelRules
  simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

/-- Productive right-peeling linear `LR(1)` grammar for `M₀`. -/
@[reducible]
public noncomputable def peelGrammar (M₀ : DPDA Q₀ T S) : CF_grammar T where
  nt := PeelNT M₀
  initial := .start
  rules := (productiveGrammar (rawPeelGrammar M₀)).rules

private theorem mem_peelGrammar_rules_imp_raw {M₀ : DPDA Q₀ T S}
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} (hr : r ∈ (peelGrammar M₀).rules) :
    IsRawPeelRule M₀ r :=
  mem_rawPeelGrammar_rules.mp (List.mem_filter.mp hr).1

public theorem rawPeelGrammar_isLinear (M₀ : DPDA Q₀ T S) :
    (rawPeelGrammar M₀).IsLinear := by
  intro r hr
  rcases mem_rawPeelGrammar_rules.mp hr with
    _ | ⟨_, _, tok, _⟩ | ⟨_, _, tok, q', Y₁, p⟩ | ⟨_, _, tok, q', Y₁, r₁, _⟩ |
    ⟨q₀, Z₀, tok, r_prev, _, δ, _, _, _, _, tok₂⟩ | ⟨q₀, Z₀, tok, r_prev, _, δ, _, tok₂⟩
  · exact Or.inr ⟨[], .upPair (Sum.inr 0) none (Sum.inr 1), [], rfl⟩
  · left
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · exact Or.inr ⟨tok.toList, .upPair q' Y₁ p, [], by simp [tokTerms]⟩
  · exact Or.inr ⟨tok.toList, .upPair q' Y₁ r₁, [], by simp [tokTerms]⟩
  · exact Or.inr ⟨[], .peel q₀ Z₀ tok r_prev δ, tok₂.toList, by simp [tokTerms]⟩
  · exact Or.inr ⟨[], .peel q₀ Z₀ tok r_prev δ, tok₂.toList, by simp [tokTerms]⟩

public theorem peelGrammar_isLinear (M₀ : DPDA Q₀ T S) :
    (peelGrammar M₀).IsLinear := by
  intro r hr
  exact rawPeelGrammar_isLinear M₀ r (mem_rawPeelGrammar_rules.mpr (mem_peelGrammar_rules_imp_raw hr))

private theorem rawPeelRule_avoids_start {M₀ : DPDA Q₀ T S}
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} (hr : IsRawPeelRule M₀ r) :
    symbol.nonterminal PeelNT.start ∉ r.2 := by
  cases hr with
  | rStart => simp
  | rPop _ _ tok _ _ _ _ => cases tok <;> simp [tokTerms]
  | rStay _ _ tok _ _ _ _ _ _ _ => cases tok <;> simp [tokTerms]
  | rEnterPeel _ _ tok _ _ _ _ _ _ _ _ => cases tok <;> simp [tokTerms]
  | rStepPeel _ _ _ _ _ _ _ _ _ _ tok₂ _ _ _ _ _ _ => cases tok₂ <;> simp [tokTerms]
  | rExitPeel _ _ _ _ _ _ _ tok₂ _ _ _ _ _ => cases tok₂ <;> simp [tokTerms]

private theorem peelGrammar_avoids_initial (M₀ : DPDA Q₀ T S)
    (r : (peelGrammar M₀).nt × List (symbol T (peelGrammar M₀).nt))
    (hr : r ∈ (peelGrammar M₀).rules) :
    symbol.nonterminal (peelGrammar M₀).initial ∉ r.2 :=
  rawPeelRule_avoids_start (mem_peelGrammar_rules_imp_raw hr)

/-! ## Soundness and Completeness of `peelGrammar M₀` -/

private def ntSem (M₀ : DPDA Q₀ T S) : PeelNT M₀ → List T → Prop
  | .start, w => (EPDA M₀).Reaches ⟨Sum.inr 0, w, [none]⟩ ⟨Sum.inr 1, [], []⟩
  | .upPair q Z p, w => (EPDA M₀).Reaches ⟨q, w, [Z]⟩ ⟨p, [], []⟩
  | .peel q₀ Z₀ _ r δ, w => (EPDA M₀).Reaches ⟨q₀, w, [Z₀]⟩ ⟨r, [], δ.val⟩

private theorem rule_ntSem_sound (M₀ : DPDA Q₀ T S)
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} (hr : IsRawPeelRule M₀ r) :
    (∀ w, r.2 = w.map symbol.terminal → ntSem M₀ r.1 w) ∧
    (∀ u B v wB, r.2 = u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal →
      ntSem M₀ B wB → ntSem M₀ r.1 (u ++ wB ++ v)) := by
  refine ⟨?_, ?_⟩
  · intro w hrhs
    cases hr with
    | rPop q Z tok p _ _ hstep =>
        have hw : tok.toList = w :=
          List.map_injective_iff.mpr (fun _ _ h => symbol.terminal.inj h) hrhs
        subst hw
        simpa [ntSem] using ReflTransGen.single (hasPDAStep_to_reaches₁ (w := []) (rest := []) hstep)
    | rStart =>
        have hmem : symbol.nonterminal (PeelNT.upPair (M₀ := M₀) (Sum.inr 0) none (Sum.inr 1)) ∈
            w.map symbol.terminal := by
          rw [← hrhs]; simp
        simp at hmem
    | rStay _ _ _ q' Y₁ p _ _ _ _ =>
        have hmem : symbol.nonterminal (PeelNT.upPair q' Y₁ p) ∈ w.map symbol.terminal := by
          rw [← hrhs]; simp
        simp at hmem
    | rEnterPeel _ _ _ q' Y₁ r₁ _ _ _ _ _ =>
        have hmem : symbol.nonterminal (PeelNT.upPair q' Y₁ r₁) ∈ w.map symbol.terminal := by
          rw [← hrhs]; simp
        simp at hmem
    | rStepPeel q₀ Z₀ tok r_prev _ δ _ _ _ _ _ _ _ _ _ _ _ =>
        have hmem : symbol.nonterminal (PeelNT.peel q₀ Z₀ tok r_prev δ) ∈ w.map symbol.terminal := by
          rw [← hrhs]; simp
        simp at hmem
    | rExitPeel q₀ Z₀ tok r_prev _ δ _ _ _ _ _ _ _ =>
        have hmem : symbol.nonterminal (PeelNT.peel q₀ Z₀ tok r_prev δ) ∈ w.map symbol.terminal := by
          rw [← hrhs]; simp
        simp at hmem
  · intro u B v wB hrhs hB
    cases hr with
    | rStart =>
        have hsp : ([] : List T).map symbol.terminal ++
            [symbol.nonterminal (PeelNT.upPair (M₀ := M₀) (Sum.inr 0) none (Sum.inr 1))] ++
            ([] : List T).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := by
          simpa using hrhs
        obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
        simpa [ntSem] using hB
    | rPop _ _ tok _ _ _ _ =>
        dsimp only at hrhs
        have hmem : symbol.nonterminal B ∈ tokTerms (N := PeelNT M₀) tok := by
          rw [hrhs]; simp
        rcases List.mem_map.mp hmem with ⟨t, _, ht⟩
        cases ht
    | rStay q Z tok q' Y₁ p _ _ _ hstep =>
        have hsp : tok.toList.map symbol.terminal ++
            [symbol.nonterminal (.upPair q' Y₁ p)] ++ ([] : List T).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := by
          simpa [tokTerms] using hrhs
        obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
        simp only [List.append_nil]
        exact ReflTransGen.head (hasPDAStep_to_reaches₁ (w := wB) (rest := []) hstep) hB
    | rEnterPeel q₀ Z₀ tok q' Y₁ r₁ δ _ _ _ hstep =>
        have hsp : tok.toList.map symbol.terminal ++
            [symbol.nonterminal (.upPair q' Y₁ r₁)] ++ ([] : List T).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := by
          simpa [tokTerms] using hrhs
        obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
        simp only [List.append_nil, ntSem] at hB ⊢
        have hfirst := hasPDAStep_to_reaches₁ (w := wB) (rest := []) hstep
        have hstk : (EPDA M₀).Reaches ⟨q', wB, Y₁ :: δ.val⟩ ⟨r₁, [], δ.val⟩ := by
          simpa using PDA.Reaches.append_stack hB δ.val
        exact ReflTransGen.head (by simpa using hfirst) hstk
    | rStepPeel q₀ Z₀ tok r_prev r' δ δ' W rest β₂ tok₂ _ _ _ hδ hδ' hstep =>
        have hsp : ([] : List T).map symbol.terminal ++
            [symbol.nonterminal (.peel q₀ Z₀ tok r_prev δ)] ++ tok₂.toList.map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := by
          simpa [tokTerms] using hrhs
        obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
        simp only [List.nil_append, ntSem] at hB ⊢
        have hinp : (EPDA M₀).Reaches ⟨q₀, wB ++ tok₂.toList, [Z₀]⟩
            ⟨r_prev, tok₂.toList, W :: rest⟩ := by
          have h1 := (PDA.unconsumed_input (r₁ := ⟨q₀, wB, [Z₀]⟩)
            (r₂ := ⟨r_prev, [], δ.val⟩) tok₂.toList).mp hB
          simpa [PDA.conf.appendInput, hδ] using h1
        have hlast : (EPDA M₀).Reaches₁ ⟨r_prev, tok₂.toList, W :: rest⟩ ⟨r', [], δ'.val⟩ := by
          rw [hδ']
          simpa using hasPDAStep_to_reaches₁ (w := []) (rest := rest) hstep
        exact hinp.tail hlast
    | rExitPeel q₀ Z₀ tok r_prev r' δ W tok₂ _ _ _ hδ hstep =>
        have hsp : ([] : List T).map symbol.terminal ++
            [symbol.nonterminal (.peel q₀ Z₀ tok r_prev δ)] ++ tok₂.toList.map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := by
          simpa [tokTerms] using hrhs
        obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
        simp only [List.nil_append, ntSem] at hB ⊢
        have hinp : (EPDA M₀).Reaches ⟨q₀, wB ++ tok₂.toList, [Z₀]⟩
            ⟨r_prev, tok₂.toList, [W]⟩ := by
          have h1 := (PDA.unconsumed_input (r₁ := ⟨q₀, wB, [Z₀]⟩)
            (r₂ := ⟨r_prev, [], δ.val⟩) tok₂.toList).mp hB
          simpa [PDA.conf.appendInput, hδ] using h1
        have hlast : (EPDA M₀).Reaches₁ ⟨r_prev, tok₂.toList, [W]⟩ ⟨r', [], []⟩ := by
          simpa using hasPDAStep_to_reaches₁ (w := []) (rest := []) hstep
        exact hinp.tail hlast

private def FormSem (M₀ : DPDA Q₀ T S) (s : List (symbol T (PeelNT M₀))) (w : List T) : Prop :=
  (s = w.map symbol.terminal) ∨
  (∃ u B v wB, s = u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal ∧
    w = u ++ wB ++ v ∧ ntSem M₀ B wB)

private theorem rawPeelGrammar_derives_sound (M₀ : DPDA Q₀ T S)
    {s : List (symbol T (rawPeelGrammar M₀).nt)} {w : List T}
    (hcnt : countNT s ≤ 1)
    (h : CF_derives (rawPeelGrammar M₀) s (w.map symbol.terminal)) :
    FormSem M₀ s w := by
  generalize htarget : (w.map (symbol.terminal (N := (rawPeelGrammar M₀).nt))) = target at h
  induction h using ReflTransGen.head_induction_on with
  | refl =>
      exact Or.inl htarget.symm
  | @head s₁ s₂ htran _ ih =>
      rcases htran with ⟨r, pre, post, hr, rfl, rfl⟩
      simp only [countNT_append, countNT_nonterminal] at hcnt
      obtain ⟨u, rfl⟩ := eq_map_terminal_of_countNT_zero (s := pre) (by omega)
      obtain ⟨v, rfl⟩ := eq_map_terminal_of_countNT_zero (s := post) (by omega)
      have hlin := rawPeelGrammar_isLinear M₀ r hr
      have hcnt₂ : countNT (u.map symbol.terminal ++ r.2 ++ v.map symbol.terminal) ≤ 1 := by
        have := linear_output_countNT_le_one hlin
        simp only [countNT_append, countNT_map_terminal]
        omega
      have hsem₂ := ih hcnt₂
      obtain ⟨hTermSound, hNTSound⟩ := rule_ntSem_sound M₀ (mem_rawPeelGrammar_rules.mp hr)
      rcases hlin with hrTerm | ⟨ur, Br, vr, hrhs⟩
      · have hrZero : countNT r.2 = 0 := by
          have hall : ∀ (l : List (symbol T (PeelNT M₀))),
              (∀ x ∈ l, ∃ t, x = symbol.terminal t) → countNT l = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ihx =>
                rcases hl x List.mem_cons_self with ⟨t, rfl⟩
                exact ihx fun y hy => hl y (List.mem_cons_of_mem _ hy)
          exact hall r.2 hrTerm
        obtain ⟨wr, hwr⟩ := eq_map_terminal_of_countNT_zero hrZero
        rcases hsem₂ with hterm₂ | ⟨u₂, B₂, v₂, _, hs₂, _, _⟩
        · have hwEq : w = u ++ wr ++ v := by
            apply List.map_injective_iff.mpr (fun _ _ heq => symbol.terminal.inj heq)
            simpa only [hwr, List.map_append, ← List.append_assoc] using hterm₂.symm
          exact Or.inr ⟨u, r.1, v, wr, rfl, hwEq, hTermSound wr hwr⟩
        · exfalso
          have hmem : symbol.nonterminal B₂ ∈
              (u ++ wr ++ v).map (symbol.terminal (N := PeelNT M₀)) := by
            have h1 : u.map (symbol.terminal (N := PeelNT M₀)) ++ r.2 ++ v.map symbol.terminal =
                (u ++ wr ++ v).map symbol.terminal := by
              rw [hwr]
              simp only [List.map_append]
            rw [← h1, hs₂]
            exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
          rcases List.mem_map.mp hmem with ⟨t, _, ht⟩
          cases ht
      · rcases hsem₂ with hterm₂ | ⟨u₂, B₂, v₂, wB, hs₂, hwEq, hBsem⟩
        · exfalso
          have hmem : symbol.nonterminal Br ∈
              w.map (symbol.terminal (N := PeelNT M₀)) := by
            rw [← hterm₂, hrhs]
            exact List.mem_append_left _
              (List.mem_append_right _
                (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
          rcases List.mem_map.mp hmem with ⟨t, _, ht⟩
          cases ht
        · have hsp : (u ++ ur).map (symbol.terminal (N := PeelNT M₀)) ++ [symbol.nonterminal Br] ++
              (vr ++ v).map symbol.terminal =
              u₂.map symbol.terminal ++ [symbol.nonterminal B₂] ++ v₂.map symbol.terminal := by
            rw [hrhs] at hs₂
            simpa only [List.map_append, ← List.append_assoc] using hs₂
          obtain ⟨huEq, hBrEq, hvEq⟩ := map_terminal_nt_split_unique hsp
          subst hBrEq
          refine Or.inr ⟨u, r.1, v, ur ++ wB ++ vr, rfl, ?_, hNTSound ur Br vr wB hrhs hBsem⟩
          rw [hwEq, ← huEq, ← hvEq]
          simp [List.append_assoc]

private theorem nt_derives_sound (M₀ : DPDA Q₀ T S) (X : PeelNT M₀) {w : List T}
    (h : CF_derives (rawPeelGrammar M₀) [symbol.nonterminal X] (w.map symbol.terminal)) :
    ntSem M₀ X w := by
  have hcnt : countNT ([symbol.nonterminal X] : List (symbol T (rawPeelGrammar M₀).nt)) ≤ 1 :=
    le_rfl
  rcases rawPeelGrammar_derives_sound M₀ hcnt h with hterm | ⟨u, B, v, wB, hs, hw, hB⟩
  · exfalso
    cases w with
    | nil => cases hterm
    | cons a ws =>
        injection hterm with hhd
        cases hhd
  · have hsp : ([] : List T).map (symbol.terminal (N := PeelNT M₀)) ++ [symbol.nonterminal X] ++
        ([] : List T).map symbol.terminal =
        u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal := hs
    obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
    simp only [List.nil_append, List.append_nil] at hw
    subst hw
    exact hB

private theorem productive_upPair_reaches (M₀ : DPDA Q₀ T S)
    {q p : EState1 M₀} {Z : EStack1 M₀}
    (hprod : productive (rawPeelGrammar M₀) (.upPair q Z p)) :
    ∃ w : List T, (EPDA M₀).Reaches ⟨q, w, [Z]⟩ ⟨p, [], []⟩ := by
  obtain ⟨w, hw⟩ := hprod
  exact ⟨w, nt_derives_sound M₀ (.upPair q Z p) hw⟩

/-! ### Completeness -/

private theorem rawPeel_derives_base {M₀ : DPDA Q₀ T S} {A : PeelNT M₀} {w : List T}
    (hr : IsRawPeelRule M₀ (A, w.map symbol.terminal)) :
    CF_derives (rawPeelGrammar M₀) [symbol.nonterminal A] (w.map symbol.terminal) :=
  CF_deri_of_tran ⟨(A, w.map symbol.terminal), [], [], mem_rawPeelGrammar_rules.mpr hr,
    by simp, by simp⟩

private theorem rawPeel_derives_step {M₀ : DPDA Q₀ T S} {A B : PeelNT M₀} {u v wB : List T}
    (hr : IsRawPeelRule M₀
      (A, u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal))
    (hB : CF_derives (rawPeelGrammar M₀) [symbol.nonterminal B] (wB.map symbol.terminal)) :
    CF_derives (rawPeelGrammar M₀) [symbol.nonterminal A] ((u ++ wB ++ v).map symbol.terminal) := by
  have ht : CF_transforms (rawPeelGrammar M₀) [symbol.nonterminal A]
      (u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal) :=
    ⟨(A, u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal),
      [], [], mem_rawPeelGrammar_rules.mpr hr, by simp, by simp⟩
  have hmid := CF_deri_with_postfix (v.map symbol.terminal)
    (CF_deri_with_prefix (u.map symbol.terminal) hB)
  rw [← List.map_append, ← List.map_append] at hmid
  exact CF_deri_of_tran_deri ht hmid

private theorem peel_chain_complete (M₀ : DPDA Q₀ T S)
    {q₀ : EState1 M₀} {Z₀ : EStack1 M₀} {tok : Option T}
    (hq₀ : isDownState q₀ = false) :
    ∀ {m : ℕ} {r p : EState1 M₀} {δ : BoundedStack M₀} {u w₂ : List T},
      isDownState r = true →
      CF_derives (rawPeelGrammar M₀) [symbol.nonterminal (.peel q₀ Z₀ tok r δ)]
        (u.map symbol.terminal) →
      (EPDA M₀).ReachesIn m ⟨r, w₂, δ.val⟩ ⟨p, [], []⟩ →
      CF_derives (rawPeelGrammar M₀) [symbol.nonterminal (.upPair q₀ Z₀ p)]
        ((u ++ w₂).map symbol.terminal)
  | 0, r, p, δ, u, w₂, _, _, hreach => by
      have heq := PDA.reachesIn_zero hreach
      obtain ⟨_, _, hstk⟩ := PDA.conf.mk.inj heq
      have h1 := δ.2.1
      simp [hstk] at h1
  | m + 1, r, p, δ, u, w₂, hr, hder, hreach => by
      obtain ⟨c, hc₁, hrest⟩ := PDA.reachesIn_iff_split_first.mpr hreach
      have hstep₁ := PDA.reaches₁_iff_reachesIn_one.mpr hc₁
      cases hδ : δ.val with
      | nil =>
          have h1 := δ.2.1
          simp [hδ] at h1
      | cons W rest =>
          rw [hδ] at hstep₁
          obtain ⟨tok₂, w₂', r', β₂, rfl, rfl, hstep⟩ := reaches₁_to_hasPDAStep hstep₁
          obtain ⟨_, _, hph⟩ := epda_step_structure M₀ hstep
          simp only [hr, Bool.true_eq_false, ↓reduceIte] at hph
          obtain ⟨hr', hβ₂le⟩ := hph
          by_cases hnil : β₂ ++ rest = []
          · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
            have hrem := PDA.reaches_on_empty_stack (PDA.reaches_of_reachesIn hrest)
            obtain ⟨hw₂', _, rfl⟩ := hrem
            subst w₂'
            have hrule := IsRawPeelRule.rExitPeel q₀ Z₀ tok r r' δ W tok₂ hq₀ hr hr' hδ hstep
            have hd := rawPeel_derives_step (u := []) (v := tok₂.toList)
              (by simpa [tokTerms] using hrule) hder
            simpa only [List.nil_append, List.append_nil] using hd
          · have hlen1 : 1 ≤ (β₂ ++ rest).length :=
              Nat.pos_iff_ne_zero.mpr (fun hz => hnil (List.length_eq_zero_iff.mp hz))
            have hlenB : (β₂ ++ rest).length ≤ maxPush1 M₀ := by
              have hδB := δ.2.2
              rw [hδ] at hδB
              simp only [List.length_append, List.length_cons] at hδB ⊢
              omega
            let δ' : BoundedStack M₀ := ⟨β₂ ++ rest, hlen1, hlenB⟩
            have hrule := IsRawPeelRule.rStepPeel q₀ Z₀ tok r r' δ δ' W rest β₂ tok₂
              hq₀ hr hr' hδ rfl hstep
            have hder' : CF_derives (rawPeelGrammar M₀)
                [symbol.nonterminal (.peel q₀ Z₀ tok r' δ')]
                ((u ++ tok₂.toList).map symbol.terminal) := by
              simpa only [List.nil_append] using rawPeel_derives_step (u := []) (v := tok₂.toList)
                (by simpa [tokTerms] using hrule) hder
            have hfin := peel_chain_complete M₀ hq₀ hr' hder' hrest
            simpa only [List.append_assoc] using hfin

private theorem upPair_complete (M₀ : DPDA Q₀ T S) :
    ∀ (n : ℕ) {q p : EState1 M₀} {Z : EStack1 M₀} {w : List T},
      isDownState q = false →
      (EPDA M₀).ReachesIn n ⟨q, w, [Z]⟩ ⟨p, [], []⟩ →
      CF_derives (rawPeelGrammar M₀) [symbol.nonterminal (.upPair q Z p)]
        (w.map symbol.terminal) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro q p Z w hq hreach
      cases n with
      | zero =>
          have heq := PDA.reachesIn_zero hreach
          obtain ⟨_, _, hstk⟩ := PDA.conf.mk.inj heq
          simp at hstk
      | succ n' =>
          have hp : isDownState p = true :=
            reaches_nonempty_to_empty_isDown M₀ (by simp) (PDA.reaches_of_reachesIn hreach)
          obtain ⟨c, hc₁, hrest⟩ := PDA.reachesIn_iff_split_first.mpr hreach
          have hstep₁ := PDA.reaches₁_iff_reachesIn_one.mpr hc₁
          obtain ⟨tok, w_rest, q', β, rfl, rfl, hstep⟩ := reaches₁_to_hasPDAStep hstep₁
          simp only [List.append_nil] at hrest
          obtain ⟨_, hβB, hph⟩ := epda_step_structure M₀ hstep
          simp only [hq, ↓reduceIte] at hph
          rcases hph with ⟨hq', hβpos⟩ | ⟨hq', rfl⟩
          · cases β with
            | nil => simp at hβpos
            | cons Y₁ α =>
                cases α with
                | nil =>
                    have hsub := ih n' (Nat.lt_succ_self n') hq' hrest
                    have hrule := IsRawPeelRule.rStay q Z tok q' Y₁ p hq hq' hp hstep
                    simpa only [List.append_nil] using rawPeel_derives_step
                      (u := tok.toList) (v := [])
                      (by simpa [tokTerms] using hrule) hsub
                | cons Y₂ αrest =>
                    let α := Y₂ :: αrest
                    have hα1 : 1 ≤ α.length := by simp [α]
                    have hαB : α.length ≤ maxPush1 M₀ := by
                      dsimp only [α]
                      simp only [List.length_cons] at hβB ⊢
                      omega
                    let δ₀ : BoundedStack M₀ := ⟨α, hα1, hαB⟩
                    have hrest' : (EPDA M₀).ReachesIn n' ⟨q', w_rest, [Y₁] ++ α⟩ ⟨p, [], []⟩ :=
                      hrest
                    obtain ⟨r₁, m₁, m₂, y₁, y₂, rfl, hm₁, _, hr₁Reach, hr₂Reach⟩ :=
                      PDA.split_stack hrest'
                    have hr₁Down : isDownState r₁ = true :=
                      reaches_nonempty_to_empty_isDown M₀ (by simp)
                        (PDA.reaches_of_reachesIn hr₁Reach)
                    have hsub₁ := ih m₁ (by omega) hq' hr₁Reach
                    have hruleEnter := IsRawPeelRule.rEnterPeel q Z tok q' Y₁ r₁ δ₀
                      hq hq' hr₁Down hstep
                    have hpeelDer : CF_derives (rawPeelGrammar M₀)
                        [symbol.nonterminal (.peel q Z tok r₁ δ₀)]
                        ((tok.toList ++ y₁).map symbol.terminal) := by
                      simpa only [List.append_nil] using rawPeel_derives_step
                        (u := tok.toList) (v := [])
                        (by simpa [tokTerms] using hruleEnter) hsub₁
                    have hchain := peel_chain_complete M₀ hq hr₁Down hpeelDer hr₂Reach
                    simpa only [List.append_assoc] using hchain
          · have hrem := PDA.reaches_on_empty_stack (PDA.reaches_of_reachesIn hrest)
            obtain ⟨hw_rest, _, rfl⟩ := hrem
            subst w_rest
            have hrule := IsRawPeelRule.rPop q Z tok q' hq hq' hstep
            simpa only [List.append_nil] using rawPeel_derives_base (w := tok.toList) hrule

public theorem peelGrammar_language (M₀ : DPDA Q₀ T S) :
    CF_language (peelGrammar M₀) = M₀.acceptsByFinalStateWithTurns 1 := by
  calc
    CF_language (peelGrammar M₀) = CF_language (rawPeelGrammar M₀) :=
      productiveGrammar_language (rawPeelGrammar M₀)
    _ = (EPDA M₀).acceptsByEmptyStack := by
      ext w
      constructor
      · intro hw
        have hsem := nt_derives_sound M₀ .start hw
        exact ⟨Sum.inr 1, hsem⟩
      · rintro ⟨p, hreach⟩
        have hp := epda_accept_state_eq_inr_one M₀ hreach
        subst p
        obtain ⟨n, hn⟩ := PDA.reaches_iff_reachesIn.mp hreach
        have hup := upPair_complete M₀ n isDownState_inr_zero hn
        have hstartRule : IsRawPeelRule M₀
            (.start, ([] : List T).map symbol.terminal ++
              [symbol.nonterminal (.upPair (Sum.inr 0) none (Sum.inr 1))] ++
              ([] : List T).map symbol.terminal) :=
          IsRawPeelRule.rStart
        change CF_derives (rawPeelGrammar M₀) [symbol.nonterminal PeelNT.start]
          (w.map symbol.terminal)
        simpa only [List.nil_append, List.append_nil] using
          rawPeel_derives_step hstartRule hup
    _ = (Stamped M₀).firstFinal.toPDA.acceptsByFinalState := by
      ext w
      exact ⟨PDA_FS_to_ES_backward (Stamped M₀).firstFinal.toPDA w,
        PDA_FS_to_ES_forward (Stamped M₀).firstFinal.toPDA w⟩
    _ = (Stamped M₀).acceptsByFinalState :=
      (Stamped M₀).firstFinal_acceptsByFinalState
    _ = M₀.acceptsByFinalStateWithTurns 1 :=
      M₀.stampTurns_acceptsByFinalState 1

/-! ## Operational Uniqueness Lemmas on `EPDA M₀` for `LR(1)` -/

private theorem epda_read_unique (M₀ : DPDA Q₀ T S)
    {q p₁ p₂ : EState1 M₀} {a : T} {Z : EStack1 M₀} {β₁ β₂ : List (EStack1 M₀)}
    (h₁ : HasPDAStep (EPDA M₀) q (some a) Z p₁ β₁)
    (h₂ : HasPDAStep (EPDA M₀) q (some a) Z p₂ β₂) :
    (p₁, β₁) = (p₂, β₂) := by
  cases q with
  | inr i =>
      simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
        PDA_FS_to_ES_trans] at h₁
  | inl qb =>
      cases Z with
      | none =>
          simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
            PDA_FS_to_ES_trans] at h₁
      | some z =>
          change (p₁, β₁) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
            (Sum.inl out.1, out.2.map some)) ''
              (Stamped M₀).firstFinal.toPDA.transition_fun qb a z at h₁
          change (p₂, β₂) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
            (Sum.inl out.1, out.2.map some)) ''
              (Stamped M₀).firstFinal.toPDA.transition_fun qb a z at h₂
          rcases h₁ with ⟨⟨pt₁, α₁⟩, hout₁, rfl, rfl⟩
          rcases h₂ with ⟨⟨pt₂, α₂⟩, hout₂, rfl, rfl⟩
          have hr₁ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [a], [z]⟩ ⟨pt₁, [], α₁⟩ :=
            Or.inl ⟨pt₁, α₁, hout₁, by simp⟩
          have hr₂ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [a], [z]⟩ ⟨pt₂, [], α₂⟩ :=
            Or.inl ⟨pt₂, α₂, hout₂, by simp⟩
          have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic hr₁ hr₂
          obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj hdet
          rfl

private theorem epda_eps_eq_drain_of_read (M₀ : DPDA Q₀ T S)
    {q pRead pEps : EState1 M₀} {a : T} {Z : EStack1 M₀} {βRead βEps : List (EStack1 M₀)}
    (hread : HasPDAStep (EPDA M₀) q (some a) Z pRead βRead)
    (heps : HasPDAStep (EPDA M₀) q none Z pEps βEps) :
    (pEps, βEps) = (Sum.inr 1, []) := by
  classical
  cases q with
  | inr i =>
      simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
        PDA_FS_to_ES_trans] at hread
  | inl qb =>
      cases Z with
      | none =>
          simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
            PDA_FS_to_ES_trans] at hread
      | some z =>
          change (pRead, βRead) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
            (Sum.inl out.1, out.2.map some)) ''
              (Stamped M₀).firstFinal.toPDA.transition_fun qb a z at hread
          change (pEps, βEps) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
            (Sum.inl out.1, out.2.map some)) ''
              (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
            if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
              {(Sum.inr 1, [])} else ∅) at heps
          rcases hread with ⟨⟨pt₁, α₁⟩, hout₁, _⟩
          rcases heps with ⟨⟨pt₂, α₂⟩, hout₂, _⟩ | hdrain
          · have hr₁ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [a], [z]⟩ ⟨pt₁, [], α₁⟩ :=
              Or.inl ⟨pt₁, α₁, hout₁, by simp⟩
            have hr₂ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [a], [z]⟩ ⟨pt₂, [a], α₂⟩ :=
              Or.inr ⟨pt₂, α₂, hout₂, by simp⟩
            have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic hr₁ hr₂
            have hbad := congrArg PDA.conf.input hdet
            simp at hbad
          · split_ifs at hdrain
            · simpa using hdrain
            · simp at hdrain

/-- Any empty-input run in `EPDA M₀` from `Sum.inl qb` to `Sum.inr 1` visits a final state of
`(Stamped M₀).firstFinal` along simulated `ε`-steps, regardless of stack bottom symbols. -/
private theorem sim_reaches_drain_witness_any_stack (M₀ : DPDA Q₀ T S) (defaultS : S)
    {qb : (Q₀ × Fin 2) × Bool} {stk drainStk : List (EStack1 M₀)}
    (h : (EPDA M₀).Reaches ⟨Sum.inl qb, [], stk⟩ ⟨Sum.inr 1, [], drainStk⟩) :
    ∃ (pf : (Q₀ × Fin 2) × Bool) (δ : List S),
      pf ∈ (Stamped M₀).firstFinal.final_states ∧
      (Stamped M₀).firstFinal.toPDA.Reaches
        ⟨qb, [], stk.map (fun x => x.getD defaultS)⟩ ⟨pf, [], δ⟩ := by
  classical
  let unopt : EStack1 M₀ → S := fun x => x.getD defaultS
  have unopt_some : ∀ z : S, unopt (some z) = z := fun _ => rfl
  let Inv : PDA.conf (EPDA M₀) → Prop := fun c =>
    (∃ (p : (Q₀ × Fin 2) × Bool) (curStk : List (EStack1 M₀)),
      c = ⟨Sum.inl p, [], curStk⟩ ∧
      (Stamped M₀).firstFinal.toPDA.Reaches
        ⟨qb, [], stk.map unopt⟩ ⟨p, [], curStk.map unopt⟩) ∨
    (c.state = Sum.inr 1 ∧ c.input = [] ∧
      ∃ (pf : (Q₀ × Fin 2) × Bool) (δ : List S),
        pf ∈ (Stamped M₀).firstFinal.final_states ∧
        (Stamped M₀).firstFinal.toPDA.Reaches
          ⟨qb, [], stk.map unopt⟩ ⟨pf, [], δ⟩)
  have hInv : ∀ c, (EPDA M₀).Reaches ⟨Sum.inl qb, [], stk⟩ c → Inv c := by
    intro c hc
    induction hc with
    | refl => exact Or.inl ⟨qb, stk, rfl, ReflTransGen.refl⟩
    | @tail d e _ hstep ih =>
        rcases ih with ⟨p, curStk, rfl, hsim⟩ | ⟨hdState, hdInp, pf, δ, hpf, hsim⟩
        · cases curStk with
          | nil => simp [PDA.Reaches₁, PDA.step] at hstep
          | cons W rest =>
              obtain ⟨tok, w', es, β, hnil, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
              cases tok with
              | some a => simp at hnil
              | none =>
                  simp only [Option.toList, List.nil_append] at hnil; subst w'
                  cases W with
                  | none =>
                      change (es, β) ∈ (if p ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                        {(Sum.inr 1, [])} else ∅) at hs
                      split_ifs at hs with hpFin
                      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        exact Or.inr ⟨rfl, rfl, p, (none :: rest).map unopt, hpFin, hsim⟩
                      · simp at hs
                  | some z =>
                      change (es, β) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                        (Sum.inl out.1, out.2.map some)) ''
                          (Stamped M₀).firstFinal.toPDA.transition_fun' p z ∪
                        if p ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                          {(Sum.inr 1, [])} else ∅) at hs
                      rcases hs with ⟨⟨p', β₀⟩, hout, rfl, rfl⟩ | hdrain
                      · have hstepFF : (Stamped M₀).firstFinal.toPDA.Reaches₁
                            ⟨p, [], z :: rest.map unopt⟩ ⟨p', [], β₀ ++ rest.map unopt⟩ :=
                          ⟨p', β₀, hout, rfl⟩
                        have hmapEq : (β₀.map some ++ rest).map unopt = β₀ ++ rest.map unopt := by
                          simp [List.map_append, List.map_map, Function.comp_def, unopt_some]
                        refine Or.inl ⟨p', β₀.map some ++ rest, rfl, ?_⟩
                        rw [hmapEq]
                        exact hsim.tail (by simpa [unopt_some] using hstepFF)
                      · split_ifs at hdrain with hpFin
                        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hdrain
                          rcases hdrain with ⟨rfl, rfl⟩
                          exact Or.inr ⟨rfl, rfl, p, (some z :: rest).map unopt, hpFin, hsim⟩
                        · simp at hdrain
        · rcases d with ⟨ds, din, dstk⟩
          simp only at hdState hdInp; subst ds; subst din
          cases dstk with
          | nil => simp [PDA.Reaches₁, PDA.step] at hstep
          | cons W rest =>
              obtain ⟨tok, w', es, β, hnil, rfl, hs⟩ := reaches₁_to_hasPDAStep hstep
              cases tok with
              | some a => simp at hnil
              | none =>
                  simp only [Option.toList, List.nil_append] at hnil; subst w'
                  simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                    PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  exact Or.inr ⟨rfl, rfl, pf, δ, hpf, hsim⟩
  rcases hInv ⟨Sum.inr 1, [], drainStk⟩ h with ⟨_, _, hbad, _⟩ | ⟨_, _, pf, δ, hpf, hsim⟩
  · cases congrArg PDA.conf.state hbad
  · exact ⟨pf, δ, hpf, hsim⟩

/-- Generalized `productiveFirstMove_unique` allowing arbitrary bottom stack tails `tail₁, tail₂`
reaching `⟨Sum.inr 1, [], []⟩`. -/
private theorem productiveFirstMove_unique_stack (M₀ : DPDA Q₀ T S)
    {q p₁ p₂ : EState1 M₀} {tok₁ tok₂ : Option T} {Z : EStack1 M₀}
    {β₁ β₂ tail₁ tail₂ : List (EStack1 M₀)} {s₁ s₂ : List T}
    (hs₁ : HasPDAStep (EPDA M₀) q tok₁ Z p₁ β₁)
    (hs₂ : HasPDAStep (EPDA M₀) q tok₂ Z p₂ β₂)
    (hr₁ : (EPDA M₀).Reaches ⟨p₁, s₁, β₁ ++ tail₁⟩ ⟨Sum.inr 1, [], []⟩)
    (hr₂ : (EPDA M₀).Reaches ⟨p₂, s₂, β₂ ++ tail₂⟩ ⟨Sum.inr 1, [], []⟩)
    (hlook : (tok₁.toList ++ s₁).take 1 = (tok₂.toList ++ s₂).take 1) :
    tok₁ = tok₂ ∧ p₁ = p₂ ∧ β₁ = β₂ := by
  classical
  cases tok₁ with
  | some a =>
      cases tok₂ with
      | some b =>
          have hab : a = b := by simpa using hlook
          subst b
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (epda_read_unique M₀ hs₁ hs₂)
          exact ⟨rfl, rfl, rfl⟩
      | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (epda_eps_eq_drain_of_read M₀ hs₁ hs₂)
          have hs₂Nil : s₂ = [] :=
            (DPDA_to_LR.drain_reaches_input_eq (Stamped M₀) hr₂).symm
          subst s₂
          simp at hlook
  | none =>
      cases tok₂ with
      | some b =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (epda_eps_eq_drain_of_read M₀ hs₂ hs₁)
          have hs₁Nil : s₁ = [] :=
            (DPDA_to_LR.drain_reaches_input_eq (Stamped M₀) hr₁).symm
          subst s₁
          simp at hlook
      | none =>
          simp only [Option.toList, List.nil_append] at hlook
          refine ⟨rfl, ?_⟩
          cases q with
          | inr i =>
              rcases i with ⟨iv, hiv⟩
              have hiv' : iv = 0 ∨ iv = 1 := by omega
              rcases hiv' with rfl | rfl
              · cases Z with
                | none =>
                    simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                      PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs₁ hs₂
                    exact ⟨hs₁.1.trans hs₂.1.symm, hs₁.2.trans hs₂.2.symm⟩
                | some z =>
                    simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                      PDA_FS_to_ES_eps] at hs₁
              · simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                  PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs₁ hs₂
                exact ⟨hs₁.1.trans hs₂.1.symm, hs₁.2.trans hs₂.2.symm⟩
          | inl qb =>
              cases Z with
              | none =>
                  change (p₁, β₁) ∈ (if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                    {(Sum.inr 1, [])} else ∅) at hs₁
                  change (p₂, β₂) ∈ (if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                    {(Sum.inr 1, [])} else ∅) at hs₂
                  split_ifs at hs₁ hs₂
                  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs₁ hs₂
                    exact ⟨hs₁.1.trans hs₂.1.symm, hs₁.2.trans hs₂.2.symm⟩
                  · simp at hs₁
              | some z =>
                  change (p₁, β₁) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                    if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                      {(Sum.inr 1, [])} else ∅) at hs₁
                  change (p₂, β₂) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                    if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                      {(Sum.inr 1, [])} else ∅) at hs₂
                  have eps_det : ∀ {pt₁ pt₂ α₁ α₂},
                      (pt₁, α₁) ∈ (Stamped M₀).firstFinal.toPDA.transition_fun' qb z →
                      (pt₂, α₂) ∈ (Stamped M₀).firstFinal.toPDA.transition_fun' qb z →
                      (pt₁, α₁) = (pt₂, α₂) := by
                    intro pt₁ pt₂ α₁ α₂ ho₁ ho₂
                    have hr₁ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [], [z]⟩ ⟨pt₁, [], α₁⟩ :=
                      ⟨pt₁, α₁, ho₁, by simp⟩
                    have hr₂ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [], [z]⟩ ⟨pt₂, [], α₂⟩ :=
                      ⟨pt₂, α₂, ho₂, by simp⟩
                    have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic hr₁ hr₂
                    obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj hdet
                    rfl
                  have sim_drain_false : ∀ {pt α sSim sDrain tailSim tailDrain},
                      qb ∈ (Stamped M₀).firstFinal.final_states →
                      (pt, α) ∈ (Stamped M₀).firstFinal.toPDA.transition_fun' qb z →
                      (EPDA M₀).Reaches ⟨Sum.inl pt, sSim, α.map some ++ tailSim⟩ ⟨Sum.inr 1, [], []⟩ →
                      (EPDA M₀).Reaches ⟨Sum.inr 1, sDrain, tailDrain⟩ ⟨Sum.inr 1, [], []⟩ →
                      sSim.take 1 = sDrain.take 1 → False := by
                    intro pt α sSim sDrain tailSim tailDrain hqb ho hSim hDrain hlk
                    have hsDrain : sDrain = [] :=
                      (DPDA_to_LR.drain_reaches_input_eq (Stamped M₀) hDrain).symm
                    subst sDrain
                    have hsSim : sSim = [] := by
                      cases sSim with | nil => rfl | cons _ _ => simp at hlk
                    subst sSim
                    obtain ⟨pf, δ, hpf, hreachFF⟩ :=
                      sim_reaches_drain_witness_any_stack M₀ z hSim
                    have hmapEq : (α.map some ++ tailSim).map (fun x => x.getD z) =
                        α ++ tailSim.map (fun x => x.getD z) := by
                      simp [List.map_append, List.map_map, Function.comp_def]
                    rw [hmapEq] at hreachFF
                    have hfirstFF : (Stamped M₀).firstFinal.toPDA.Reaches₁
                        ⟨qb, [], z :: tailSim.map (fun x => x.getD z)⟩
                        ⟨pt, [], α ++ tailSim.map (fun x => x.getD z)⟩ :=
                      ⟨pt, α, ho, rfl⟩
                    exact (Stamped M₀).firstFinal_no_final_to_final_epsilon hqb
                      (TransGen.head' hfirstFF hreachFF) hpf
                  rcases hs₁ with ⟨⟨pt₁, α₁⟩, ho₁, rfl, rfl⟩ | hd₁ <;>
                    rcases hs₂ with ⟨⟨pt₂, α₂⟩, ho₂, rfl, rfl⟩ | hd₂
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eps_det ho₁ ho₂)
                    exact ⟨rfl, rfl⟩
                  · split_ifs at hd₂ with hqb
                    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd₂
                      rcases hd₂ with ⟨rfl, rfl⟩
                      exact False.elim (sim_drain_false hqb ho₁ hr₁ hr₂ hlook)
                    · simp at hd₂
                  · split_ifs at hd₁ with hqb
                    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd₁
                      rcases hd₁ with ⟨rfl, rfl⟩
                      exact False.elim (sim_drain_false hqb ho₂ hr₂ hr₁ hlook.symm)
                    · simp at hd₁
                  · split_ifs at hd₁ hd₂
                    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd₁ hd₂
                      exact ⟨hd₁.1.trans hd₂.1.symm, hd₁.2.trans hd₂.2.symm⟩
                    · simp at hd₁

/-! ### Deterministic Phase-`0` Runs & Cycle Elimination -/

/-- Counted Phase-`0`-staying computations in `EPDA M₀`. -/
private inductive Phase0ReachesIn (M₀ : DPDA Q₀ T S) :
    ℕ → PDA.conf (EPDA M₀) → PDA.conf (EPDA M₀) → Prop where
  | refl (c : PDA.conf (EPDA M₀)) (hc : isDownState c.state = false) :
      Phase0ReachesIn M₀ 0 c c
  | step {n : ℕ} {q p : EState1 M₀} {tok : Option T} {w : List T}
      {Z : EStack1 M₀} {rest β : List (EStack1 M₀)} {target : PDA.conf (EPDA M₀)}
      (hq : isDownState q = false) (hp : isDownState p = false)
      (hs : HasPDAStep (EPDA M₀) q tok Z p β)
      (hrest : Phase0ReachesIn M₀ n ⟨p, w, β ++ rest⟩ target) :
      Phase0ReachesIn M₀ (n + 1) ⟨q, tok.toList ++ w, Z :: rest⟩ target

private theorem Phase0ReachesIn.toReaches {M₀ : DPDA Q₀ T S} {n : ℕ}
    {c₁ c₂ : PDA.conf (EPDA M₀)} (h : Phase0ReachesIn M₀ n c₁ c₂) :
    (EPDA M₀).Reaches c₁ c₂ := by
  induction h with
  | refl => exact ReflTransGen.refl
  | step _ _ hs _ ih => exact ReflTransGen.head (hasPDAStep_to_reaches₁ hs) ih

private theorem Phase0ReachesIn.zero_eq {M₀ : DPDA Q₀ T S}
    {c₁ c₂ : PDA.conf (EPDA M₀)} (h : Phase0ReachesIn M₀ 0 c₁ c₂) :
    c₁ = c₂ ∧ isDownState c₁.state = false := by
  cases h with
  | refl _ hc => exact ⟨rfl, hc⟩

private theorem Phase0ReachesIn.uncons_conf {M₀ : DPDA Q₀ T S} {n : ℕ}
    {c₁ target : PDA.conf (EPDA M₀)}
    (h : Phase0ReachesIn M₀ (n + 1) c₁ target) :
    ∃ q p tok w Z rest β, c₁ = ⟨q, tok.toList ++ w, Z :: rest⟩ ∧
      isDownState q = false ∧ isDownState p = false ∧
      HasPDAStep (EPDA M₀) q tok Z p β ∧
      Phase0ReachesIn M₀ n ⟨p, w, β ++ rest⟩ target := by
  cases h with
  | step hq hp hs hrest => exact ⟨_, _, _, _, _, _, _, rfl, hq, hp, hs, hrest⟩

private theorem Phase0ReachesIn.uncons {M₀ : DPDA Q₀ T S} {n : ℕ}
    {q : EState1 M₀} {input : List T} {Z : EStack1 M₀} {rest : List (EStack1 M₀)}
    {target : PDA.conf (EPDA M₀)}
    (h : Phase0ReachesIn M₀ (n + 1) ⟨q, input, Z :: rest⟩ target) :
    ∃ p tok w β, isDownState q = false ∧ isDownState p = false ∧
      input = tok.toList ++ w ∧
      HasPDAStep (EPDA M₀) q tok Z p β ∧
      Phase0ReachesIn M₀ n ⟨p, w, β ++ rest⟩ target := by
  obtain ⟨q', p, tok, w, Z', rest', β, heq, hq, hp, hs, hrest⟩ := h.uncons_conf
  obtain ⟨rfl, rfl, hstk⟩ := PDA.conf.mk.inj heq
  obtain ⟨rfl, rfl⟩ := List.cons.inj hstk
  exact ⟨p, tok, w, β, hq, hp, rfl, hs, hrest⟩

private theorem Phase0ReachesIn.snoc {M₀ : DPDA Q₀ T S} {n : ℕ}
    {c₁ : PDA.conf (EPDA M₀)} {q p : EState1 M₀} {tok : Option T}
    {Z : EStack1 M₀} {rest β : List (EStack1 M₀)}
    (h₁ : Phase0ReachesIn M₀ n c₁ ⟨q, [], Z :: rest⟩)
    (hp : isDownState p = false)
    (hs : HasPDAStep (EPDA M₀) q tok Z p β) :
    Phase0ReachesIn M₀ (n + 1) ⟨c₁.state, c₁.input ++ tok.toList, c₁.stack⟩
      ⟨p, [], β ++ rest⟩ := by
  generalize hc₂ : (⟨q, [], Z :: rest⟩ : PDA.conf (EPDA M₀)) = c₂ at h₁
  induction h₁ with
  | refl c hc =>
      cases hc₂
      have hc' : isDownState q = false := hc
      simpa only [List.nil_append, List.append_nil] using
        Phase0ReachesIn.step hc' hp hs (Phase0ReachesIn.refl ⟨p, [], β ++ rest⟩ hp)
  | @step m qs ps toks ws Zs rests βs target hqs hps hss hrests ih =>
      simp only [List.append_assoc]
      exact Phase0ReachesIn.step hqs hps hss (ih hc₂)

private theorem phase0_step_det (M₀ : DPDA Q₀ T S)
    {q p₁ p₂ : EState1 M₀} {tok₁ tok₂ : Option T} {Z : EStack1 M₀}
    {β₁ β₂ : List (EStack1 M₀)}
    (hp₁ : isDownState p₁ = false) (hp₂ : isDownState p₂ = false)
    (hs₁ : HasPDAStep (EPDA M₀) q tok₁ Z p₁ β₁)
    (hs₂ : HasPDAStep (EPDA M₀) q tok₂ Z p₂ β₂) :
    (tok₁ = none ↔ tok₂ = none) ∧ (tok₁ = tok₂ → p₁ = p₂ ∧ β₁ = β₂) := by
  classical
  cases tok₁ with
  | some a =>
      cases tok₂ with
      | some b =>
          refine ⟨by simp, fun h => ?_⟩
          injection h with hab; subst b
          exact Prod.mk.inj (epda_read_unique M₀ hs₁ hs₂)
      | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (epda_eps_eq_drain_of_read M₀ hs₁ hs₂)
          simp at hp₂
  | none =>
      cases tok₂ with
      | some b =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (epda_eps_eq_drain_of_read M₀ hs₂ hs₁)
          simp at hp₁
      | none =>
          refine ⟨by simp, fun _ => ?_⟩
          cases q with
          | inr i =>
              rcases i with ⟨iv, hiv⟩
              have hiv' : iv = 0 ∨ iv = 1 := by omega
              rcases hiv' with rfl | rfl
              · cases Z with
                | none =>
                    simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                      PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs₁ hs₂
                    exact ⟨hs₁.1.trans hs₂.1.symm, hs₁.2.trans hs₂.2.symm⟩
                | some z =>
                    simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                      PDA_FS_to_ES_eps] at hs₁
              · simp only [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                  PDA_FS_to_ES_eps, Set.mem_singleton_iff, Prod.mk.injEq] at hs₁
                rcases hs₁ with ⟨rfl, _⟩
                simp at hp₁
          | inl qb =>
              cases Z with
              | none =>
                  change (p₁, β₁) ∈ (if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                    {(Sum.inr 1, [])} else ∅) at hs₁
                  split_ifs at hs₁
                  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs₁
                    rcases hs₁ with ⟨rfl, _⟩; simp at hp₁
                  · simp at hs₁
              | some z =>
                  change (p₁, β₁) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                    if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                      {(Sum.inr 1, [])} else ∅) at hs₁
                  change (p₂, β₂) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                    (Sum.inl out.1, out.2.map some)) ''
                      (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                    if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                      {(Sum.inr 1, [])} else ∅) at hs₂
                  rcases hs₁ with ⟨⟨pt₁, α₁⟩, ho₁, rfl, rfl⟩ | hd₁
                  · rcases hs₂ with ⟨⟨pt₂, α₂⟩, ho₂, rfl, rfl⟩ | hd₂
                    · have hr₁ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [], [z]⟩ ⟨pt₁, [], α₁⟩ :=
                        ⟨pt₁, α₁, ho₁, by simp⟩
                      have hr₂ : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qb, [], [z]⟩ ⟨pt₂, [], α₂⟩ :=
                        ⟨pt₂, α₂, ho₂, by simp⟩
                      have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic hr₁ hr₂
                      obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj hdet
                      exact ⟨rfl, rfl⟩
                    · split_ifs at hd₂
                      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd₂
                        rcases hd₂ with ⟨rfl, _⟩; simp at hp₂
                      · simp at hd₂
                  · split_ifs at hd₁
                    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd₁
                      rcases hd₁ with ⟨rfl, _⟩; simp at hp₁
                    · simp at hd₁

/-- Synchronization of two deterministic Phase-`0`-staying runs whose inputs share a common
extension `u₁ ++ tail₁ = u₂ ++ tail₂`. -/
private theorem phase0_prefix_sync (M₀ : DPDA Q₀ T S) :
    ∀ {m₁ m₂ : ℕ} {q : EState1 M₀} {u₁ u₂ tail₁ tail₂ : List T} {stk : List (EStack1 M₀)}
      {q₁ q₂ : EState1 M₀} {stk₁ stk₂ : List (EStack1 M₀)},
      Phase0ReachesIn M₀ m₁ ⟨q, u₁, stk⟩ ⟨q₁, [], stk₁⟩ →
      Phase0ReachesIn M₀ m₂ ⟨q, u₂, stk⟩ ⟨q₂, [], stk₂⟩ →
      u₁ ++ tail₁ = u₂ ++ tail₂ →
      (m₁ ≤ m₂ → ∃ u_diff, u₂ = u₁ ++ u_diff ∧
        Phase0ReachesIn M₀ (m₂ - m₁) ⟨q₁, u_diff, stk₁⟩ ⟨q₂, [], stk₂⟩) := by
  intro m₁
  induction m₁ with
  | zero =>
      intro m₂ q u₁ u₂ tail₁ tail₂ stk q₁ q₂ stk₁ stk₂ h₁ h₂ _ _
      obtain ⟨heq, _⟩ := h₁.zero_eq
      obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj heq
      exact ⟨u₂, by simp, by simpa using h₂⟩
  | succ m₁ ih =>
      intro m₂ q u₁ u₂ tail₁ tail₂ stk q₁ q₂ stk₁ stk₂ h₁ h₂ hword hle
      cases m₂ with
      | zero => omega
      | succ m₂ =>
          obtain ⟨q'₁, p₁, tok₁, w₁, Z, rest, β₁, heq₁, _, hp₁, hs₁, hr₁⟩ := h₁.uncons_conf
          obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj heq₁
          obtain ⟨p₂, tok₂, w₂, β₂, _, hp₂, rfl, hs₂, hr₂⟩ := h₂.uncons
          obtain ⟨hnoneIff, hsameTok⟩ := phase0_step_det M₀ hp₁ hp₂ hs₁ hs₂
          have htokEq : tok₁ = tok₂ := by
            cases tok₁ with
            | none => exact (hnoneIff.mp rfl).symm
            | some a =>
                cases tok₂ with
                | none =>
                    have ht₁ : some a = (none : Option T) := hnoneIff.mpr rfl
                    cases ht₁
                | some b =>
                    simp only [Option.toList, List.cons_append, List.cons.injEq] at hword
                    exact congrArg some hword.1
          subst tok₂
          obtain ⟨rfl, rfl⟩ := hsameTok rfl
          have hword' : w₁ ++ tail₁ = w₂ ++ tail₂ := by
            cases tok₁ with
            | none => simpa using hword
            | some a =>
                simp only [Option.toList, List.cons_append, List.cons.injEq] at hword
                exact hword.2
          obtain ⟨u_diff, rfl, hrem⟩ := ih hr₁ hr₂ hword' (by omega)
          exact ⟨u_diff, by simp [List.append_assoc], by simpa using hrem⟩

private theorem phase0_prefix_sync_eq (M₀ : DPDA Q₀ T S)
    {m : ℕ} {q : EState1 M₀} {u₁ u₂ tail₁ tail₂ : List T} {stk : List (EStack1 M₀)}
    {q₁ q₂ : EState1 M₀} {stk₁ stk₂ : List (EStack1 M₀)}
    (h₁ : Phase0ReachesIn M₀ m ⟨q, u₁, stk⟩ ⟨q₁, [], stk₁⟩)
    (h₂ : Phase0ReachesIn M₀ m ⟨q, u₂, stk⟩ ⟨q₂, [], stk₂⟩)
    (hword : u₁ ++ tail₁ = u₂ ++ tail₂) :
    u₁ = u₂ ∧ q₁ = q₂ ∧ stk₁ = stk₂ := by
  obtain ⟨u_diff, rfl, hzero⟩ := phase0_prefix_sync M₀ h₁ h₂ hword le_rfl
  rw [Nat.sub_self] at hzero
  obtain ⟨heq, _⟩ := hzero.zero_eq
  obtain ⟨rfl, hud, rfl⟩ := PDA.conf.mk.inj heq
  exact ⟨by simp [hud], rfl, rfl⟩

/-- Strip an untouched bottom stack suffix from a `Phase0ReachesIn` computation. -/
private theorem phase0_strip_bottom (M₀ : DPDA Q₀ T S) :
    ∀ {d : ℕ} {q₁ q₂ : EState1 M₀} {w : List T} {top bottom out : List (EStack1 M₀)},
      top ≠ [] →
      Phase0ReachesIn M₀ d ⟨q₁, w, top ++ bottom⟩ ⟨q₂, [], out⟩ →
      ∃ topOut, topOut ≠ [] ∧ out = topOut ++ bottom ∧
        Phase0ReachesIn M₀ d ⟨q₁, w, top⟩ ⟨q₂, [], topOut⟩
  | 0, q₁, q₂, w, top, bottom, out, htop, h => by
      obtain ⟨heq, hc⟩ := h.zero_eq
      obtain ⟨rfl, rfl, rfl⟩ := PDA.conf.mk.inj heq
      exact ⟨top, htop, rfl, Phase0ReachesIn.refl _ hc⟩
  | d + 1, q₁, q₂, w, top, bottom, out, htop, h => by
      cases top with
      | nil => exact False.elim (htop rfl)
      | cons Z topRest =>
          simp only [List.cons_append] at h
          obtain ⟨p, tok, w', β, hq, hp, rfl, hs, hrest⟩ := h.uncons
          obtain ⟨_, _, hph⟩ := epda_step_structure M₀ hs
          simp only [hq, ↓reduceIte] at hph
          have hβ1 : 1 ≤ β.length := by
            rcases hph with ⟨_, hlen⟩ | ⟨hpTrue, _⟩
            · exact hlen
            · rw [hp] at hpTrue; cases hpTrue
          have htopNext : β ++ topRest ≠ [] := by
            intro hnil
            have : (β ++ topRest).length = 0 := congrArg List.length hnil
            simp only [List.length_append] at this; omega
          have hrest' : Phase0ReachesIn M₀ d ⟨p, w', (β ++ topRest) ++ bottom⟩ ⟨q₂, [], out⟩ := by
            simpa [List.append_assoc] using hrest
          obtain ⟨topOut, hne, houtEq, hstrip⟩ := phase0_strip_bottom M₀ htopNext hrest'
          exact ⟨topOut, hne, houtEq, Phase0ReachesIn.step hq hp hs hstrip⟩

/-- Project a `Phase0ReachesIn` empty-input path from `Sum.inl qb` onto `(Stamped M₀).firstFinal`. -/
private theorem phase0_eps_to_firstFinal_chain (M₀ : DPDA Q₀ T S) :
    ∀ {d : ℕ} {qb : (Q₀ × Fin 2) × Bool} {γ₀ : List S} {qEnd : EState1 M₀}
      {stkEnd : List (EStack1 M₀)},
      γ₀ ≠ [] →
      Phase0ReachesIn M₀ d ⟨Sum.inl qb, [], γ₀.map some⟩ ⟨qEnd, [], stkEnd⟩ →
      ∃ pf γEnd, qEnd = Sum.inl pf ∧ stkEnd = γEnd.map some ∧ γEnd ≠ [] ∧
        ((d = 0 ∧ pf = qb ∧ γEnd = γ₀) ∨
          (0 < d ∧ TransGen (@PDA.Reaches₁ _ _ _ _ _ _ (Stamped M₀).firstFinal.toPDA)
            ⟨qb, [], γ₀⟩ ⟨pf, [], γEnd⟩))
  | 0, qb, γ₀, qEnd, stkEnd, hγ₀, h => by
      obtain ⟨heq, _⟩ := h.zero_eq
      obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj heq
      exact ⟨qb, γ₀, rfl, rfl, hγ₀, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | d + 1, qb, γ₀, qEnd, stkEnd, hγ₀, h => by
      cases γ₀ with
      | nil => exact False.elim (hγ₀ rfl)
      | cons z zs =>
          simp only [List.map_cons] at h
          obtain ⟨p, tok, w, β, hq, hp, hnil, hs, hrest⟩ := h.uncons
          classical
          cases tok with
          | some a => simp at hnil
          | none =>
              simp only [Option.toList, List.nil_append] at hnil
              subst w
              change (p, β) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                (Sum.inl out.1, out.2.map some)) ''
                  (Stamped M₀).firstFinal.toPDA.transition_fun' qb z ∪
                if qb ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                  {(Sum.inr 1, [])} else ∅) at hs
              rcases hs with ⟨⟨p', β₀⟩, ho, rfl, rfl⟩ | hdrain
              · obtain ⟨_, _, hph⟩ := epda_step_structure M₀ (tok := none) (Z := some z)
                  (q := Sum.inl qb) (p := Sum.inl p') (β := β₀.map some)
                  (by change _ ∈ _ ∪ _; exact Or.inl ⟨(p', β₀), ho, rfl⟩)
                simp only [hq, ↓reduceIte] at hph
                have hβ₀pos : 1 ≤ β₀.length := by
                  rcases hph with ⟨_, hlen⟩ | ⟨hpTrue, _⟩
                  · simpa using hlen
                  · rw [hp] at hpTrue; cases hpTrue
                have hnextNe : β₀ ++ zs ≠ [] := by
                  intro hnil
                  have : (β₀ ++ zs).length = 0 := congrArg List.length hnil
                  simp only [List.length_append] at this; omega
                have hrest' : Phase0ReachesIn M₀ d
                    ⟨Sum.inl p', [], (β₀ ++ zs).map some⟩ ⟨qEnd, [], stkEnd⟩ := by
                  simpa [List.map_append] using hrest
                obtain ⟨pf, γEnd, rfl, rfl, hγEndNe, htr⟩ :=
                  phase0_eps_to_firstFinal_chain M₀ hnextNe hrest'
                have hfirst : (Stamped M₀).firstFinal.toPDA.Reaches₁
                    ⟨qb, [], z :: zs⟩ ⟨p', [], β₀ ++ zs⟩ :=
                  ⟨p', β₀, ho, rfl⟩
                refine ⟨pf, γEnd, rfl, rfl, hγEndNe, Or.inr ⟨by omega, ?_⟩⟩
                rcases htr with ⟨_, rfl, rfl⟩ | ⟨_, htrans⟩
                · exact TransGen.single hfirst
                · exact TransGen.head hfirst htrans
              · split_ifs at hdrain
                · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hdrain
                  rcases hdrain with ⟨rfl, _⟩; simp at hp
                · simp at hdrain

/-- Direct proof that a nonempty Phase-`0`-staying `ε`-cycle at `(q', Z)` makes `[Z]`
unpoppable in `EPDA M₀` on every input `w_prod`. -/
private theorem no_productive_phase0_eps_cycle (M₀ : DPDA Q₀ T S)
    {w_prod : List T} {d : ℕ} (hd : 0 < d) {q' p' : EState1 M₀} {Z : EStack1 M₀}
    {stk₁ stk₂ : List (EStack1 M₀)}
    (hcycle : Phase0ReachesIn M₀ d ⟨q', [], Z :: stk₁⟩ ⟨q', [], Z :: stk₂⟩) :
    ¬ (EPDA M₀).Reaches ⟨q', w_prod, [Z]⟩ ⟨p', [], []⟩ := by
  classical
  -- 1. Strip `stk₁` to obtain a `d`-step cycle from `[Z]` to `Z :: cycleTail`.
  have hcycle' : Phase0ReachesIn M₀ d ⟨q', [], [Z] ++ stk₁⟩ ⟨q', [], Z :: stk₂⟩ := hcycle
  obtain ⟨topOut, htopNe, houtEq, hpure⟩ :=
    phase0_strip_bottom M₀ (by simp) hcycle'
  cases topOut with
  | nil => exact False.elim (htopNe rfl)
  | cons W cycleTail =>
      simp only [List.cons_append, List.cons.injEq] at houtEq
      obtain ⟨hWZ, _⟩ := houtEq
      subst W
      cases d with
      | zero => omega
      | succ d' =>
          obtain ⟨pNext, tok, wRem, βFirst, hq', hpNext, hnilFirst, hsFirst, hrestPure⟩ := hpure.uncons
          have hStepStruct := epda_step_structure M₀ hsFirst
          have hq'NotInr0 : q' ≠ Sum.inr 0 := by
            cases d' with
            | zero =>
                obtain ⟨heq, _⟩ := hrestPure.zero_eq
                obtain ⟨hpEq, _, _⟩ := PDA.conf.mk.inj heq
                subst pNext
                exact hStepStruct.1
            | succ d'' =>
                have : ∀ {m : ℕ} {c t : PDA.conf (EPDA M₀)},
                    0 < m → Phase0ReachesIn M₀ m c t → t.state ≠ Sum.inr 0 := by
                  intro m c t hm hmReach
                  induction hmReach with
                  | refl => omega
                  | @step m₀ qm pm tokm wm Zm restm βm tgtm hqm hpm hsm hrm ihm =>
                      cases m₀ with
                      | zero =>
                          obtain ⟨heq, _⟩ := hrm.zero_eq
                          rw [← heq]
                          exact (epda_step_structure M₀ hsm).1
                      | succ _ => exact ihm (by omega)
                exact this (by omega) hrestPure
          have hq'Inl : ∃ qb₀ z₀, q' = Sum.inl qb₀ ∧ Z = some z₀ := by
            cases q' with
            | inr i =>
                rcases i with ⟨iv, hiv⟩
                have : iv = 0 ∨ iv = 1 := by omega
                rcases this with rfl | rfl
                · exact False.elim (hq'NotInr0 rfl)
                · simp [isDownState] at hq'
            | inl qb₀ =>
                cases Z with
                | none =>
                    cases tok with
                    | some a =>
                        simp [HasPDAStep, EPDA, DPDA_to_LR.emptyStackPDA, PDA_FS_to_ES_pda,
                          PDA_FS_to_ES_trans] at hsFirst
                    | none =>
                        change (pNext, βFirst) ∈
                          (if qb₀ ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                            {(Sum.inr 1, [])} else ∅) at hsFirst
                        split_ifs at hsFirst
                        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hsFirst
                          rcases hsFirst with ⟨rfl, _⟩; simp at hpNext
                        · simp at hsFirst
                | some z₀ => exact ⟨qb₀, z₀, rfl, rfl⟩
          obtain ⟨qb₀, z₀, rfl, rfl⟩ := hq'Inl
          obtain ⟨pf, γEnd, hpfEq, hstkEq, _, _⟩ :=
            phase0_eps_to_firstFinal_chain M₀ (γ₀ := [z₀]) (by simp) hpure
          injection hpfEq with hpfEq'; subst pf
          have forced_segment : ∀ {m : ℕ} {qbCur : (Q₀ × Fin 2) × Bool} {γCur : List S},
              γCur ≠ [] →
              (Stamped M₀).firstFinal.toPDA.Reaches ⟨qb₀, [], [z₀]⟩ ⟨qbCur, [], γCur⟩ →
              Phase0ReachesIn M₀ m ⟨Sum.inl qbCur, [], γCur.map some⟩
                ⟨Sum.inl qb₀, [], γEnd.map some⟩ →
              ∀ (n : ℕ) (rest : List (EStack1 M₀)) (target : PDA.conf (EPDA M₀)),
                n ≤ m →
                (EPDA M₀).ReachesIn n ⟨Sum.inl qbCur, w_prod, γCur.map some ++ rest⟩ target →
                target.stack ≠ [] ∧
                  (n = m → target = ⟨Sum.inl qb₀, w_prod, γEnd.map some ++ rest⟩) := by
            intro m
            induction m with
            | zero =>
                intro qbCur γCur hγCur _ hm0 n rest target hnm hreachN
                have hn0 : n = 0 := by omega
                subst n
                have htEq := PDA.reachesIn_zero hreachN
                subst target
                obtain ⟨heq0, _⟩ := hm0.zero_eq
                obtain ⟨hstate0, _, hstk0⟩ := PDA.conf.mk.inj heq0
                injection hstate0 with hqbEq; subst qbCur
                refine ⟨?_, fun _ => by simp [hstk0]⟩
                cases γCur with
                | nil => exact False.elim (hγCur rfl)
                | cons _ _ => simp
            | succ m ih =>
                intro qbCur γCur hγCur hbefore hmSucc n rest target hnm hreachN
                cases γCur with
                | nil => exact False.elim (hγCur rfl)
                | cons zc zcs =>
                    cases n with
                    | zero =>
                        have htEq := PDA.reachesIn_zero hreachN
                        subst target
                        exact ⟨by simp, fun hbad => by omega⟩
                    | succ n' =>
                        simp only [List.map_cons] at hmSucc hreachN
                        obtain ⟨pMid, tokMid, wMid, βMid, hqCur, hpMid, hnilMid, hsMid, hmRest⟩ := hmSucc.uncons
                        cases tokMid with
                        | some a => simp at hnilMid
                        | none =>
                            simp only [Option.toList, List.nil_append] at hnilMid
                            subst wMid
                            change (pMid, βMid) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                              (Sum.inl out.1, out.2.map some)) ''
                                (Stamped M₀).firstFinal.toPDA.transition_fun' qbCur zc ∪
                              if qbCur ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                                {(Sum.inr 1, [])} else ∅) at hsMid
                            rcases hsMid with ⟨⟨qbNext, β₀⟩, hoMid, rfl, rfl⟩ | hdrainMid
                            · have hβ₀pos : 1 ≤ β₀.length := by
                                obtain ⟨_, _, hph⟩ := epda_step_structure M₀ (tok := none)
                                  (q := Sum.inl qbCur) (Z := some zc) (p := Sum.inl qbNext)
                                  (β := β₀.map some) (by change _ ∈ _ ∪ _; exact Or.inl ⟨(qbNext, β₀), hoMid, rfl⟩)
                                simp only [hqCur, ↓reduceIte] at hph
                                rcases hph with ⟨_, hlen⟩ | ⟨hpT, _⟩
                                · simpa using hlen
                                · rw [hpMid] at hpT; cases hpT
                              have hγNextNe : β₀ ++ zcs ≠ [] := by
                                intro hnil
                                have : (β₀ ++ zcs).length = 0 := congrArg List.length hnil
                                simp only [List.length_append] at this; omega
                              have hmRest' : Phase0ReachesIn M₀ m
                                  ⟨Sum.inl qbNext, [], (β₀ ++ zcs).map some⟩
                                  ⟨Sum.inl qb₀, [], γEnd.map some⟩ := by
                                simpa [List.map_append] using hmRest
                              obtain ⟨pf', γEnd', hpf', _, _, htailFF⟩ :=
                                phase0_eps_to_firstFinal_chain M₀ hγNextNe hmRest'
                              injection hpf' with hpf''; subst pf'
                              have hstepFF : (Stamped M₀).firstFinal.toPDA.Reaches₁
                                  ⟨qbCur, [], zc :: zcs⟩ ⟨qbNext, [], β₀ ++ zcs⟩ :=
                                ⟨qbNext, β₀, hoMid, rfl⟩
                              have hafterFF : TransGen
                                  (@PDA.Reaches₁ _ _ _ _ _ _ (Stamped M₀).firstFinal.toPDA)
                                  ⟨qbCur, [], zc :: zcs⟩ ⟨qb₀, [], γEnd'⟩ := by
                                rcases htailFF with ⟨_, rfl, rfl⟩ | ⟨_, htr⟩
                                · exact TransGen.single hstepFF
                                · exact TransGen.head hstepFF htr
                              have hnotFin : qbCur ∉ (Stamped M₀).firstFinal.final_states :=
                                fun hfin => (Stamped M₀).firstFinal_no_return_through_final
                                  hbefore hfin hafterFF
                              obtain ⟨c1, hc1, hremN⟩ := PDA.reachesIn_iff_split_first.mpr hreachN
                              have hs1 := PDA.reaches₁_iff_reachesIn_one.mpr hc1
                              obtain ⟨tok1, w1, p1, β1, hw1, rfl, hstep1⟩ := reaches₁_to_hasPDAStep hs1
                              have hc1Eq : tok1 = none ∧ w1 = w_prod ∧ p1 = Sum.inl qbNext ∧ β1 = β₀.map some := by
                                cases tok1 with
                                | some a =>
                                    exfalso
                                    change (p1, β1) ∈ (fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                                      (Sum.inl out.1, out.2.map some)) ''
                                        (Stamped M₀).firstFinal.toPDA.transition_fun qbCur a zc at hstep1
                                    rcases hstep1 with ⟨⟨pt1, α1⟩, hr1, _⟩
                                    have hstepRead : (Stamped M₀).firstFinal.toPDA.Reaches₁
                                        ⟨qbCur, [a], [zc]⟩ ⟨pt1, [], α1⟩ :=
                                      Or.inl ⟨pt1, α1, hr1, by simp⟩
                                    have hstepEps : (Stamped M₀).firstFinal.toPDA.Reaches₁
                                        ⟨qbCur, [a], [zc]⟩ ⟨qbNext, [a], β₀⟩ :=
                                      Or.inr ⟨qbNext, β₀, hoMid, by simp⟩
                                    have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic
                                      hstepRead hstepEps
                                    have hbad := congrArg PDA.conf.input hdet
                                    simp at hbad
                                | none =>
                                    simp only [Option.toList, List.nil_append] at hw1
                                    subst w1
                                    change (p1, β1) ∈ ((fun out : ((Q₀ × Fin 2) × Bool) × List S =>
                                      (Sum.inl out.1, out.2.map some)) ''
                                        (Stamped M₀).firstFinal.toPDA.transition_fun' qbCur zc ∪
                                      if qbCur ∈ (Stamped M₀).firstFinal.toPDA.final_states then
                                        {(Sum.inr 1, [])} else ∅) at hstep1
                                    rcases hstep1 with ⟨⟨pt1, α1⟩, ho1, rfl, rfl⟩ | hdr1
                                    · have hr1 : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qbCur, [], [zc]⟩ ⟨pt1, [], α1⟩ :=
                                        ⟨pt1, α1, ho1, by simp⟩
                                      have hr2 : (Stamped M₀).firstFinal.toPDA.Reaches₁ ⟨qbCur, [], [zc]⟩ ⟨qbNext, [], β₀⟩ :=
                                        ⟨qbNext, β₀, hoMid, by simp⟩
                                      have hdet := (Stamped M₀).firstFinal.toPDA_step_deterministic hr1 hr2
                                      obtain ⟨rfl, _, rfl⟩ := PDA.conf.mk.inj hdet
                                      exact ⟨rfl, rfl, rfl, rfl⟩
                                    · rw [if_neg hnotFin] at hdr1
                                      simp at hdr1
                              rcases hc1Eq with ⟨rfl, hw1Eq, rfl, rfl⟩
                              subst w1
                              have hremN' : (EPDA M₀).ReachesIn n'
                                  ⟨Sum.inl qbNext, w_prod, (β₀ ++ zcs).map some ++ rest⟩ target := by
                                simpa [List.map_append, List.append_assoc] using hremN
                              obtain ⟨htNe, htEq⟩ := ih hγNextNe (hbefore.tail hstepFF) hmRest'
                                n' rest target (by omega) hremN'
                              exact ⟨htNe, fun hnmEq => htEq (by omega)⟩
                            · split_ifs at hdrainMid
                              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hdrainMid
                                rcases hdrainMid with ⟨rfl, _⟩; simp at hpMid
                              · simp at hdrainMid
          have hpureEnd : Phase0ReachesIn M₀ (d' + 1) ⟨Sum.inl qb₀, [], [z₀].map some⟩
              ⟨Sum.inl qb₀, [], γEnd.map some⟩ := by
            simpa [← hstkEq] using hpure
          have hγEndHead : γEnd.map some = some z₀ :: cycleTail := hstkEq.symm
          have no_empty : ∀ (N : ℕ) (rest : List (EStack1 M₀)) (target : PDA.conf (EPDA M₀)),
              (EPDA M₀).ReachesIn N ⟨Sum.inl qb₀, w_prod, some z₀ :: rest⟩ target →
              target.stack ≠ [] := by
            intro N
            induction N using Nat.strongRecOn with
            | ind N ihN =>
                intro rest target hN
                by_cases hle : N ≤ d' + 1
                · exact (forced_segment (by simp) ReflTransGen.refl hpureEnd N rest target hle
                    (by simpa using hN)).1
                · have split_at : ∀ (a b : ℕ) {c₁ c₃ : PDA.conf (EPDA M₀)},
                      (EPDA M₀).ReachesIn (a + b) c₁ c₃ →
                      ∃ c₂, (EPDA M₀).ReachesIn a c₁ c₂ ∧ (EPDA M₀).ReachesIn b c₂ c₃ := by
                    intro a
                    induction a with
                    | zero =>
                        intro b c₁ c₃ hab
                        exact ⟨c₁, PDA.ReachesIn.refl c₁, by simpa using hab⟩
                    | succ a iha =>
                        intro b c₁ c₃ hab
                        have hab' : (EPDA M₀).ReachesIn ((a + b) + 1) c₁ c₃ := by
                          simpa [Nat.succ_add] using hab
                        obtain ⟨cmid, h1, h2⟩ := PDA.reachesIn_iff_split_first.mpr hab'
                        obtain ⟨c₂, ha, hb⟩ := iha b h2
                        exact ⟨c₂, PDA.reachesIn_iff_split_first.mp ⟨cmid, h1, ha⟩, hb⟩
                  have hNeq : N = (d' + 1) + (N - (d' + 1)) := by omega
                  rw [hNeq] at hN
                  obtain ⟨cmid, hfirstD, hremD⟩ := split_at (d' + 1) (N - (d' + 1)) hN
                  have hmidEq := (forced_segment (by simp) ReflTransGen.refl hpureEnd
                    (d' + 1) rest cmid le_rfl (by simpa using hfirstD)).2 rfl
                  subst cmid
                  rw [hγEndHead] at hremD
                  exact ihN (N - (d' + 1)) (by omega) (cycleTail ++ rest) target
                    (by simpa [List.append_assoc] using hremD)
          intro hreachEmpty
          obtain ⟨N, hN⟩ := PDA.reaches_iff_reachesIn.mp hreachEmpty
          exact no_empty N [] ⟨p', [], []⟩ hN rfl

/-! ## Top-Down Sentential Form Invariant & `CoreIsLRk 1` for `peelGrammar M₀` -/

private def SententialInv (M₀ : DPDA Q₀ T S) (u : List T) (X : PeelNT M₀) (s : List T) : Prop :=
  match X with
  | .start => u = [] ∧ s = []
  | .upPair q Z p =>
      ∃ m Γ, Phase0ReachesIn M₀ m ⟨Sum.inr 0, u, [none]⟩ ⟨q, [], Z :: Γ⟩ ∧
        (EPDA M₀).Reaches ⟨p, s, Γ⟩ ⟨Sum.inr 1, [], []⟩
  | .peel q₀ Z₀ _ r δ =>
      ∃ m Γ, Phase0ReachesIn M₀ m ⟨Sum.inr 0, u, [none]⟩ ⟨q₀, [], Z₀ :: Γ⟩ ∧
        (EPDA M₀).Reaches ⟨r, s, δ.val ++ Γ⟩ ⟨Sum.inr 1, [], []⟩

omit [Fintype T] in
private theorem norm_introUp_form {N : Type} (u s : List T) (tok : Option T) (X : N) :
    u.map symbol.terminal ++ (tokTerms tok ++ [symbol.nonterminal X]) ++ s.map symbol.terminal =
      (u ++ tok.toList).map symbol.terminal ++ [symbol.nonterminal X] ++ s.map symbol.terminal := by
  rw [tokTerms, ← List.append_assoc (u.map _), ← List.map_append]

omit [Fintype T] in
private theorem norm_peelStep_form {N : Type} (u s : List T) (tok : Option T) (X : N) :
    u.map symbol.terminal ++ ([symbol.nonterminal X] ++ tokTerms tok) ++ s.map symbol.terminal =
      u.map symbol.terminal ++ [symbol.nonterminal X] ++ (tok.toList ++ s).map symbol.terminal := by
  rw [tokTerms, ← List.append_assoc (u.map _), List.append_assoc (u.map _ ++ [_]),
    ← List.map_append]

private theorem sententialInv_of_derivesRightmost (M₀ : DPDA Q₀ T S)
    {sForm : List (symbol T (peelGrammar M₀).nt)}
    (h : (peelGrammar M₀).DerivesRightmost [symbol.nonterminal (peelGrammar M₀).initial] sForm) :
    ∀ {u : List T} {X : PeelNT M₀} {s : List T},
      sForm = u.map symbol.terminal ++ [symbol.nonterminal X] ++ s.map symbol.terminal →
      SententialInv M₀ u X s := by
  induction h with
  | refl =>
      intro u X s hsForm
      have hsp : ([] : List T).map (symbol.terminal (N := (peelGrammar M₀).nt)) ++
          [symbol.nonterminal PeelNT.start] ++ ([] : List T).map symbol.terminal =
          u.map symbol.terminal ++ [symbol.nonterminal X] ++ s.map symbol.terminal := hsForm
      obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
      exact ⟨rfl, rfl⟩
  | @tail mid after hprev hstep ih =>
      intro u X s hafter
      rcases hstep with ⟨r, hr, pPre, sPost, hmid, hrhsPost⟩
      have hcntMid := derivesRightmost_countNT_le_one (peelGrammar_isLinear M₀) hprev
      rw [hmid] at hcntMid
      simp only [countNT_append, countNT_nonterminal, countNT_map_terminal] at hcntMid
      obtain ⟨uPre, rfl⟩ := eq_map_terminal_of_countNT_zero (s := pPre) (by omega)
      have hInvMid := ih hmid
      have hraw := mem_peelGrammar_rules_imp_raw hr
      have hsp := hrhsPost.symm.trans hafter
      cases hraw with
      | rStart =>
          rcases hInvMid with ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
          exact ⟨0, [], Phase0ReachesIn.refl _ isDownState_inr_zero, ReflTransGen.refl⟩
      | rPop _ _ tok _ _ _ _ =>
          exfalso
          have hc := congrArg countNT hsp
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | rStay q Z tok q' Y₁ p hq hq' _ hstepPDA =>
          rw [norm_introUp_form] at hsp
          obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
          obtain ⟨m, Γ, hph0, hdown⟩ := hInvMid
          exact ⟨m + 1, Γ, hph0.snoc hq' hstepPDA, hdown⟩
      | rEnterPeel q₀ Z₀ tok q' Y₁ r₁ δ hq₀ hq' _ hstepPDA =>
          rw [norm_introUp_form] at hsp
          obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
          obtain ⟨m, Γ, hph0, hdown⟩ := hInvMid
          exact ⟨m + 1, δ.val ++ Γ, hph0.snoc hq' hstepPDA, hdown⟩
      | rStepPeel q₀ Z₀ tok r_prev r' δ δ' W rest β₂ tok₂ _ _ _ hδ hδ' hstepPDA =>
          rw [norm_peelStep_form] at hsp
          obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
          obtain ⟨m, Γ, hph0, hdown⟩ := hInvMid
          refine ⟨m, Γ, hph0, ?_⟩
          rw [hδ, List.cons_append]
          have hfirst := hasPDAStep_to_reaches₁ (w := sPost) (rest := rest ++ Γ) hstepPDA
          rw [hδ'] at hdown
          exact ReflTransGen.head (by simpa [List.append_assoc] using hfirst)
            (by simpa [List.append_assoc] using hdown)
      | rExitPeel q₀ Z₀ tok r_prev r' δ W tok₂ _ _ _ hδ hstepPDA =>
          rw [norm_peelStep_form] at hsp
          obtain ⟨rfl, rfl, rfl⟩ := map_terminal_nt_split_unique hsp
          obtain ⟨m, Γ, hph0, hdown⟩ := hInvMid
          refine ⟨m, Γ, hph0, ?_⟩
          rw [hδ, List.singleton_append]
          have hfirst := hasPDAStep_to_reaches₁ (w := sPost) (rest := Γ) hstepPDA
          exact ReflTransGen.head (by simpa using hfirst) hdown

/-- Classification of rules in `peelGrammar M₀` into the 4 disjoint right-hand-side shapes. -/
private inductive RuleShape (M₀ : DPDA Q₀ T S) :
    PeelNT M₀ × List (symbol T (PeelNT M₀)) → Prop where
  | startRule :
      RuleShape M₀ (.start, [symbol.nonterminal (.upPair (Sum.inr 0) none (Sum.inr 1))])
  | popRule (q : EState1 M₀) (Z : EStack1 M₀) (tok : Option T) (p : EState1 M₀)
      (hq : isDownState q = false) (hp : isDownState p = true)
      (hstep : HasPDAStep (EPDA M₀) q tok Z p []) :
      RuleShape M₀ (.upPair q Z p, tokTerms tok)
  | introUpRule (lhs : PeelNT M₀) (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (q' : EState1 M₀) (Y₁ : EStack1 M₀) (p' : EState1 M₀) (extra : List (EStack1 M₀))
      (hq₀ : isDownState q₀ = false) (hq' : isDownState q' = false) (hp' : isDownState p' = true)
      (hstep : HasPDAStep (EPDA M₀) q₀ tok Z₀ q' (Y₁ :: extra))
      (hlhs : (extra = [] ∧ lhs = .upPair q₀ Z₀ p') ∨
        (∃ δ : BoundedStack M₀, extra = δ.val ∧ lhs = .peel q₀ Z₀ tok p' δ)) :
      RuleShape M₀ (lhs, tokTerms tok ++ [symbol.nonterminal (.upPair q' Y₁ p')])
  | peelStepRule (lhs : PeelNT M₀) (q₀ : EState1 M₀) (Z₀ : EStack1 M₀) (tok : Option T)
      (r_prev r' : EState1 M₀) (δ : BoundedStack M₀)
      (W : EStack1 M₀) (rest β₂ : List (EStack1 M₀)) (tok₂ : Option T)
      (hδ : δ.val = W :: rest) (hstep : HasPDAStep (EPDA M₀) r_prev tok₂ W r' β₂)
      (hlhs : (β₂ ++ rest = [] ∧ lhs = .upPair q₀ Z₀ r') ∨
        (∃ δ' : BoundedStack M₀, δ'.val = β₂ ++ rest ∧ lhs = .peel q₀ Z₀ tok r' δ')) :
      RuleShape M₀ (lhs, [symbol.nonterminal (.peel q₀ Z₀ tok r_prev δ)] ++ tokTerms tok₂)

private theorem ruleShape_of_raw {M₀ : DPDA Q₀ T S}
    {r : PeelNT M₀ × List (symbol T (PeelNT M₀))} (hr : IsRawPeelRule M₀ r) :
    RuleShape M₀ r := by
  cases hr with
  | rStart => exact .startRule
  | rPop q Z tok p hq hp hs => exact .popRule q Z tok p hq hp hs
  | rStay q Z tok q' Y₁ p hq hq' hp hs =>
      exact .introUpRule _ q Z tok q' Y₁ p [] hq hq' hp hs (Or.inl ⟨rfl, rfl⟩)
  | rEnterPeel q₀ Z₀ tok q' Y₁ r₁ δ hq₀ hq' hr₁ hs =>
      exact .introUpRule _ q₀ Z₀ tok q' Y₁ r₁ δ.val hq₀ hq' hr₁ hs (Or.inr ⟨δ, rfl, rfl⟩)
  | rStepPeel q₀ Z₀ tok r_prev r' δ δ' W rest β₂ tok₂ _ _ _ hδ hδ' hs =>
      exact .peelStepRule _ q₀ Z₀ tok r_prev r' δ W rest β₂ tok₂ hδ hs (Or.inr ⟨δ', hδ', rfl⟩)
  | rExitPeel q₀ Z₀ tok r_prev r' δ W tok₂ _ _ _ hδ hs =>
      exact .peelStepRule _ q₀ Z₀ tok r_prev r' δ W [] [] tok₂ hδ hs (Or.inl ⟨rfl, rfl⟩)

public theorem peelGrammar_coreIsLR1 (M₀ : DPDA Q₀ T S) :
    (peelGrammar M₀).CoreIsLRk 1 := by
  intro r₁ r₂ hr₁ hr₂ p₁ p₂ s₁ s₂ y hd₁ hd₂ hform hlook
  have hlk : s₁.take 1 = y.take 1 := lrLookahead_one_eq_iff_take_one.mp hlook
  -- Both `p₁` and `p₂` are purely terminal strings by linearity!
  have hp₁Term : ∃ u₁ : List T, p₁ = u₁.map symbol.terminal := by
    have hc := derivesRightmost_countNT_le_one (peelGrammar_isLinear M₀) hd₁
    simp only [countNT_append, countNT_nonterminal, countNT_map_terminal] at hc
    exact eq_map_terminal_of_countNT_zero (by omega)
  have hp₂Term : ∃ u₂ : List T, p₂ = u₂.map symbol.terminal := by
    have hc := derivesRightmost_countNT_le_one (peelGrammar_isLinear M₀) hd₂
    simp only [countNT_append, countNT_nonterminal, countNT_map_terminal] at hc
    exact eq_map_terminal_of_countNT_zero (by omega)
  obtain ⟨u₁, rfl⟩ := hp₁Term
  obtain ⟨u₂, rfl⟩ := hp₂Term
  have hInv₁ := sententialInv_of_derivesRightmost M₀ hd₁ rfl
  have hInv₂ := sententialInv_of_derivesRightmost M₀ hd₂ rfl
  have hprod₁ := productiveGrammar_rules_productive hr₁
  have hprod₂ := productiveGrammar_rules_productive hr₂
  -- Helper: extract `(m, Γ)` for `introUpRule` LHS
  have inv_of_introUp : ∀ {lhs q₀ Z₀ tok p' extra u s},
      ((extra = [] ∧ lhs = PeelNT.upPair q₀ Z₀ p') ∨
        (∃ δ : BoundedStack M₀, extra = δ.val ∧ lhs = PeelNT.peel q₀ Z₀ tok p' δ)) →
      SententialInv M₀ u lhs s →
      ∃ m Γ, Phase0ReachesIn M₀ m ⟨Sum.inr 0, u, [none]⟩ ⟨q₀, [], Z₀ :: Γ⟩ := by
    rintro lhs q₀ Z₀ tok p' extra u s (⟨rfl, rfl⟩ | ⟨δ, rfl, rfl⟩) hinv
    · obtain ⟨m, Γ, hph, _⟩ := hinv; exact ⟨m, Γ, hph⟩
    · obtain ⟨m, Γ, hph, _⟩ := hinv; exact ⟨m, Γ, hph⟩
  -- Helper: extract downstream reachability for `peelStepRule` LHS
  have reach_of_peelStep : ∀ {lhs q₀ Z₀ tok r' rest β₂ u s},
      ((β₂ ++ rest = [] ∧ lhs = PeelNT.upPair q₀ Z₀ r') ∨
        (∃ δ' : BoundedStack M₀, δ'.val = β₂ ++ rest ∧ lhs = PeelNT.peel q₀ Z₀ tok r' δ')) →
      SententialInv M₀ u lhs s →
      ∃ Γ, (EPDA M₀).Reaches ⟨r', s, β₂ ++ (rest ++ Γ)⟩ ⟨Sum.inr 1, [], []⟩ := by
    rintro lhs q₀ Z₀ tok r' rest β₂ u s (⟨hnil, rfl⟩ | ⟨δ', hδ', rfl⟩) hinv
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
      obtain ⟨_, Γ, _, hdown⟩ := hinv
      exact ⟨Γ, by simpa using hdown⟩
    · obtain ⟨_, Γ, _, hdown⟩ := hinv
      rw [hδ'] at hdown
      exact ⟨Γ, by simpa [List.append_assoc] using hdown⟩
  -- Case split on `RuleShape` of `r₁` and `r₂`
  cases ruleShape_of_raw (mem_peelGrammar_rules_imp_raw hr₁) with
  | startRule =>
      rcases hInv₁ with ⟨rfl, rfl⟩
      cases ruleShape_of_raw (mem_peelGrammar_rules_imp_raw hr₂) with
      | startRule =>
          rcases hInv₂ with ⟨rfl, _⟩
          exact ⟨rfl, rfl⟩
      | popRule _ _ tok₂ _ _ _ _ =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | introUpRule _ _ _ tok₂ q' _ _ _ _ _ _ hs₂ _ =>
          exfalso
          dsimp only at hform
          rw [norm_introUp_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          injection hnt with hq'Eq
          exact (epda_step_structure M₀ hs₂).1 hq'Eq
      | peelStepRule _ _ _ _ _ _ _ _ _ _ tok₂ _ _ _ =>
          exfalso
          dsimp only at hform
          rw [norm_peelStep_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          cases hnt
  | popRule q₁ Z₁ tok₁ p₁_tgt hq₁ hp₁_tgt hs₁ =>
      cases ruleShape_of_raw (mem_peelGrammar_rules_imp_raw hr₂) with
      | startRule =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | introUpRule _ _ _ tok₂ _ _ _ _ _ _ _ _ _ =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | peelStepRule _ _ _ _ _ _ _ _ _ _ tok₂ _ _ _ =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | popRule q₂ Z₂ tok₂ p₂_tgt hq₂ hp₂_tgt hs₂ =>
          -- Shape A vs Shape A!
          have hword : u₁ ++ (tok₁.toList ++ y) = u₂ ++ (tok₂.toList ++ s₂) := by
            dsimp only at hform
            have hm : ((u₂ ++ tok₂.toList) ++ s₂).map (symbol.terminal (N := (peelGrammar M₀).nt)) =
                ((u₁ ++ tok₁.toList) ++ y).map symbol.terminal := by
              simpa only [tokTerms, List.map_append] using hform
            have hinj := (List.map_injective_iff.mpr (fun _ _ heq => symbol.terminal.inj heq) hm).symm
            simpa only [List.append_assoc] using hinj
          obtain ⟨k₁, Γ₁, hph₁, hdown₁⟩ := hInv₁
          obtain ⟨k₂, Γ₂, hph₂, hdown₂⟩ := hInv₂
          have hkeq : k₁ = k₂ := by
            by_contra hkne
            rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
            · obtain ⟨u_diff, hu₂Eq, hremPh⟩ :=
                phase0_prefix_sync M₀ hph₁ hph₂ hword (Nat.le_of_lt hlt)
              have hkpos : 0 < k₂ - k₁ := by omega
              cases hrem : k₂ - k₁ with
              | zero => omega
              | succ kd =>
                  rw [hrem] at hremPh
                  obtain ⟨qNext, tokNext, wNext, βNext, _, hqNext, huDiffEq, hsNext, hrestNext⟩ :=
                    hremPh.uncons
                  subst u_diff
                  have hmidReach : (EPDA M₀).Reaches
                      ⟨qNext, wNext ++ tok₂.toList ++ s₂, βNext ++ Γ₁⟩
                      ⟨q₂, tok₂.toList ++ s₂, Z₂ :: Γ₂⟩ := by
                    have hbase := hrestNext.toReaches
                    have hlifted := (PDA.unconsumed_input
                      (r₁ := ⟨qNext, wNext, βNext ++ Γ₁⟩) (r₂ := ⟨q₂, [], Z₂ :: Γ₂⟩)
                      (tok₂.toList ++ s₂)).mp hbase
                    simpa [PDA.conf.appendInput, List.append_assoc] using hlifted
                  have hpop₂ : (EPDA M₀).Reaches₁
                      ⟨q₂, tok₂.toList ++ s₂, Z₂ :: Γ₂⟩ ⟨p₂_tgt, s₂, Γ₂⟩ := by
                    simpa using hasPDAStep_to_reaches₁ (w := s₂) (rest := Γ₂) hs₂
                  have hfull₂ : (EPDA M₀).Reaches
                      ⟨qNext, wNext ++ tok₂.toList ++ s₂, βNext ++ Γ₁⟩ ⟨Sum.inr 1, [], []⟩ :=
                    hmidReach.trans (ReflTransGen.head hpop₂ hdown₂)
                  have htailEq : tok₁.toList ++ y = (tokNext.toList ++ wNext) ++ tok₂.toList ++ s₂ := by
                    have : u₁ ++ (tok₁.toList ++ y) =
                        u₁ ++ ((tokNext.toList ++ wNext) ++ (tok₂.toList ++ s₂)) := by
                      simpa [hu₂Eq, List.append_assoc] using hword
                    have hcancel := list_append_cancel_left this
                    simpa [List.append_assoc] using hcancel
                  have hlkPop : (tok₁.toList ++ s₁).take 1 =
                      (tokNext.toList ++ (wNext ++ tok₂.toList ++ s₂)).take 1 := by
                    have h1 : (tok₁.toList ++ s₁).take 1 = (tok₁.toList ++ y).take 1 :=
                      take_one_append_of_take_one hlk
                    rw [h1, htailEq]
                    simp [List.append_assoc]
                  obtain ⟨_, hpEq, _⟩ := productiveFirstMove_unique_stack M₀
                    hs₁ hsNext (by simpa using hdown₁) hfull₂ hlkPop
                  rw [hpEq] at hp₁_tgt
                  rw [hqNext] at hp₁_tgt
                  cases hp₁_tgt
            · obtain ⟨u_diff, hu₁Eq, hremPh⟩ :=
                phase0_prefix_sync M₀ hph₂ hph₁ hword.symm (Nat.le_of_lt hgt)
              cases hrem : k₁ - k₂ with
              | zero => omega
              | succ kd =>
                  rw [hrem] at hremPh
                  obtain ⟨qNext, tokNext, wNext, βNext, _, hqNext, huDiffEq, hsNext, hrestNext⟩ :=
                    hremPh.uncons
                  subst u_diff
                  have hmidReach : (EPDA M₀).Reaches
                      ⟨qNext, wNext ++ tok₁.toList ++ s₁, βNext ++ Γ₂⟩
                      ⟨q₁, tok₁.toList ++ s₁, Z₁ :: Γ₁⟩ := by
                    have hbase := hrestNext.toReaches
                    have hlifted := (PDA.unconsumed_input
                      (r₁ := ⟨qNext, wNext, βNext ++ Γ₂⟩) (r₂ := ⟨q₁, [], Z₁ :: Γ₁⟩)
                      (tok₁.toList ++ s₁)).mp hbase
                    simpa [PDA.conf.appendInput, List.append_assoc] using hlifted
                  have hpop₁ : (EPDA M₀).Reaches₁
                      ⟨q₁, tok₁.toList ++ s₁, Z₁ :: Γ₁⟩ ⟨p₁_tgt, s₁, Γ₁⟩ := by
                    simpa using hasPDAStep_to_reaches₁ (w := s₁) (rest := Γ₁) hs₁
                  have hfull₁ : (EPDA M₀).Reaches
                      ⟨qNext, wNext ++ tok₁.toList ++ s₁, βNext ++ Γ₂⟩ ⟨Sum.inr 1, [], []⟩ :=
                    hmidReach.trans (ReflTransGen.head hpop₁ hdown₁)
                  have htailEq : tok₂.toList ++ s₂ = (tokNext.toList ++ wNext) ++ tok₁.toList ++ y := by
                    have : u₂ ++ (tok₂.toList ++ s₂) =
                        u₂ ++ ((tokNext.toList ++ wNext) ++ (tok₁.toList ++ y)) := by
                      simpa [hu₁Eq, List.append_assoc] using hword.symm
                    have hcancel := list_append_cancel_left this
                    simpa [List.append_assoc] using hcancel
                  have hlkPop : (tok₂.toList ++ s₂).take 1 =
                      (tokNext.toList ++ (wNext ++ tok₁.toList ++ s₁)).take 1 := by
                    rw [htailEq]
                    have h1 := take_one_append_of_take_one
                      (a := tokNext.toList ++ wNext ++ tok₁.toList) hlk.symm
                    simpa [List.append_assoc] using h1
                  obtain ⟨_, hpEq, _⟩ := productiveFirstMove_unique_stack M₀
                    hs₂ hsNext (by simpa using hdown₂) hfull₁ hlkPop
                  rw [hpEq] at hp₂_tgt
                  rw [hqNext] at hp₂_tgt
                  cases hp₂_tgt
          subst k₂
          obtain ⟨rfl, rfl, hstkEq⟩ := phase0_prefix_sync_eq M₀ hph₁ hph₂ hword
          simp only [List.cons.injEq] at hstkEq
          obtain ⟨rfl, rfl⟩ := hstkEq
          have htailEq : tok₁.toList ++ y = tok₂.toList ++ s₂ :=
            list_append_cancel_left hword
          have hlkEq : (tok₁.toList ++ s₁).take 1 = (tok₂.toList ++ s₂).take 1 := by
            rw [← htailEq]
            exact take_one_append_of_take_one hlk
          obtain ⟨rfl, rfl, _⟩ := productiveFirstMove_unique_stack M₀
            hs₁ hs₂ (by simpa using hdown₁) (by simpa using hdown₂) hlkEq
          exact ⟨rfl, rfl⟩
  | introUpRule lhs₁ q₀₁ Z₀₁ tok₁ q'₁ Y₁ p'₁ extra₁ hq₀₁ hq'₁ hp'₁ hs₁ hlhs₁ =>
      cases ruleShape_of_raw (mem_peelGrammar_rules_imp_raw hr₂) with
      | startRule =>
          exfalso
          rcases hInv₂ with ⟨rfl, _⟩
          dsimp only at hform
          rw [norm_introUp_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          injection hnt with hq'Eq
          exact (epda_step_structure M₀ hs₁).1 hq'Eq.symm
      | popRule _ _ tok₂ _ _ _ _ =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | peelStepRule _ _ _ _ _ _ _ _ _ _ tok₂ _ _ _ =>
          exfalso
          dsimp only at hform
          rw [norm_peelStep_form, norm_introUp_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          cases hnt
      | introUpRule lhs₂ q₀₂ Z₀₂ tok₂ q'₂ Y₂ p'₂ extra₂ hq₀₂ hq'₂ hp'₂ hs₂ hlhs₂ =>
          -- Shape B vs Shape B!
          dsimp only at hform
          rw [norm_introUp_form, norm_introUp_form] at hform
          obtain ⟨hUeq, hntEq, _⟩ := map_terminal_nt_split_unique hform
          injection hntEq with hq'Eq hYEq hp'Eq
          subst q'₂; subst Y₂; subst p'₂
          obtain ⟨k₁, Γ₁, hph₁⟩ := inv_of_introUp hlhs₁ hInv₁
          obtain ⟨k₂, Γ₂, hph₂⟩ := inv_of_introUp hlhs₂ hInv₂
          have hfull₁ : Phase0ReachesIn M₀ (k₁ + 1) ⟨Sum.inr 0, u₁ ++ tok₁.toList, [none]⟩
              ⟨q'₁, [], Y₁ :: (extra₁ ++ Γ₁)⟩ := by
            simpa using hph₁.snoc hq'₁ hs₁
          have hfull₂ : Phase0ReachesIn M₀ (k₂ + 1) ⟨Sum.inr 0, u₂ ++ tok₂.toList, [none]⟩
              ⟨q'₁, [], Y₁ :: (extra₂ ++ Γ₂)⟩ := by
            simpa using hph₂.snoc hq'₁ hs₂
          -- Productivity of `.upPair q'₁ Y₁ p'₁` from `hprod₁`!
          have hupProd : productive (rawPeelGrammar M₀) (.upPair q'₁ Y₁ p'₁) :=
            hprod₁.2 (.upPair q'₁ Y₁ p'₁) (by simp)
          obtain ⟨w_prod, hw_prod⟩ := productive_upPair_reaches M₀ hupProd
          have hkeq : k₁ = k₂ := by
            by_contra hkne
            rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
            · obtain ⟨u_diff, hUdiff, hcyc⟩ := phase0_prefix_sync M₀ hfull₁ hfull₂
                (tail₁ := []) (tail₂ := []) (by simp [hUeq]) (by omega)
              have hudiffNil : u_diff = [] := by
                have : (u₁ ++ tok₁.toList) ++ [] = (u₁ ++ tok₁.toList) ++ u_diff := by
                  simpa [hUeq] using hUdiff
                exact (list_append_cancel_left this).symm
              subst u_diff
              exact no_productive_phase0_eps_cycle M₀ (by omega) hcyc hw_prod
            · obtain ⟨u_diff, hUdiff, hcyc⟩ := phase0_prefix_sync M₀ hfull₂ hfull₁
                (tail₁ := []) (tail₂ := []) (by simp [hUeq]) (by omega)
              have hudiffNil : u_diff = [] := by
                have : (u₂ ++ tok₂.toList) ++ [] = (u₂ ++ tok₂.toList) ++ u_diff := by
                  simpa [← hUeq] using hUdiff
                exact (list_append_cancel_left this).symm
              subst u_diff
              exact no_productive_phase0_eps_cycle M₀ (by omega) hcyc hw_prod
          subst k₂
          obtain ⟨rfl, rfl, hstkEq⟩ := phase0_prefix_sync_eq M₀ hph₁ hph₂ hUeq.symm
          simp only [List.cons.injEq] at hstkEq
          obtain ⟨rfl, _⟩ := hstkEq
          have htokListEq : tok₁.toList = tok₂.toList := list_append_cancel_left hUeq.symm
          have htokEq : tok₁ = tok₂ := option_toList_injective htokListEq
          subst tok₂
          obtain ⟨_, hsameOut⟩ := phase0_step_det M₀ hq'₁ hq'₁ hs₁ hs₂
          obtain ⟨_, hβEq⟩ := hsameOut rfl
          simp only [List.cons.injEq] at hβEq
          have hextraEq : extra₁ = extra₂ := hβEq.2
          subst extra₂
          refine ⟨rfl, Prod.ext ?_ rfl⟩
          rcases hlhs₁ with ⟨rfl, rfl⟩ | ⟨δ₁, he₁, rfl⟩ <;>
            rcases hlhs₂ with ⟨he₂, rfl⟩ | ⟨δ₂, he₂, rfl⟩
          · rfl
          · have h1 := δ₂.2.1; simp [← he₂] at h1
          · have h1 := δ₁.2.1; simp [← he₁, he₂] at h1
          · have hδeq : δ₁ = δ₂ := Subtype.ext (he₁.symm.trans he₂)
            rw [hδeq]
  | peelStepRule lhs₁ q₀₁ Z₀₁ tok₁ r_prev₁ r'₁ δ₁ W₁ rest₁ β₁ step₁ hδ₁ hs₁ hlhs₁ =>
      cases ruleShape_of_raw (mem_peelGrammar_rules_imp_raw hr₂) with
      | startRule =>
          exfalso
          rcases hInv₂ with ⟨rfl, _⟩
          dsimp only at hform
          rw [norm_peelStep_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          cases hnt
      | popRule _ _ tok₂ _ _ _ _ =>
          exfalso
          dsimp only at hform
          have hc := congrArg countNT hform
          simp [tokTerms, countNT_append, countNT_map_terminal] at hc
      | introUpRule _ _ _ tok₂ _ _ _ _ _ _ _ _ _ =>
          exfalso
          dsimp only at hform
          rw [norm_introUp_form, norm_peelStep_form] at hform
          obtain ⟨_, hnt, _⟩ := map_terminal_nt_split_unique hform
          cases hnt
      | peelStepRule lhs₂ q₀₂ Z₀₂ tok₂ r_prev₂ r'₂ δ₂ W₂ rest₂ β₂ step₂ hδ₂ hs₂ hlhs₂ =>
          -- Shape C vs Shape C!
          dsimp only at hform
          rw [norm_peelStep_form, norm_peelStep_form] at hform
          obtain ⟨huEq, hntEq, htailEq⟩ := map_terminal_nt_split_unique hform
          subst u₂
          injection hntEq with hq₀Eq hZ₀Eq htokEq hrprevEq hδEq
          subst q₀₂; subst Z₀₂; subst tok₂; subst r_prev₂; subst δ₂
          have hwCons : W₁ :: rest₁ = W₂ :: rest₂ := hδ₁.symm.trans hδ₂
          simp only [List.cons.injEq] at hwCons
          obtain ⟨rfl, rfl⟩ := hwCons
          obtain ⟨Γ₁, hrDown₁⟩ := reach_of_peelStep hlhs₁ hInv₁
          obtain ⟨Γ₂, hrDown₂⟩ := reach_of_peelStep hlhs₂ hInv₂
          have hlkStep : (step₁.toList ++ s₁).take 1 = (step₂.toList ++ s₂).take 1 := by
            rw [htailEq]
            exact take_one_append_of_take_one hlk
          obtain ⟨rfl, rfl, rfl⟩ := productiveFirstMove_unique_stack M₀
            hs₁ hs₂ hrDown₁ hrDown₂ hlkStep
          refine ⟨rfl, Prod.ext ?_ rfl⟩
          rcases hlhs₁ with ⟨hnil₁, rfl⟩ | ⟨δ'₁, hδ'₁, rfl⟩ <;>
            rcases hlhs₂ with ⟨hnil₂, rfl⟩ | ⟨δ'₂, hδ'₂, rfl⟩
          · rfl
          · have h1 := δ'₂.2.1; simp [hδ'₂, hnil₁] at h1
          · have h1 := δ'₁.2.1; simp [hδ'₁, hnil₂] at h1
          · have hδ'Eq : δ'₁ = δ'₂ := Subtype.ext (hδ'₁.trans hδ'₂.symm)
            rw [hδ'Eq]

public theorem peelGrammar_isLR1 (M₀ : DPDA Q₀ T S) :
    (peelGrammar M₀).IsLRk 1 :=
  isLRk_of_coreIsLRk_of_avoids_initial (peelGrammar_avoids_initial M₀)
    (peelGrammar_coreIsLR1 M₀)

end

end DeterministicLinear.OneTurnToLR

/-! ## Language-Level Theorem (`1-Turn DPDA → DetLinear_k 1`) -/

section LanguageLevel

variable {T : Type} [Fintype T]

/-- Every `1`-turn DPDA language over a finite alphabet is generated by a linear `LR(1)` grammar. -/
public theorem is_DetLinear_k_one_of_is_kTurnDPDA_one {L : Language T}
    (h : is_kTurnDPDA 1 L) : is_DetLinear_k 1 L := by
  obtain ⟨Q₀, S, _, _, M₀, rfl⟩ := (is_kTurnDPDA_iff_acceptsWithTurns 1 L).mp h
  exact is_DetLinear_k_iff_via_cfg.mpr
    ⟨DeterministicLinear.OneTurnToLR.peelGrammar M₀,
      DeterministicLinear.OneTurnToLR.peelGrammar_isLinear M₀,
      DeterministicLinear.OneTurnToLR.peelGrammar_isLR1 M₀,
      DeterministicLinear.OneTurnToLR.peelGrammar_language M₀⟩

/-- Every `1`-turn DPDA language over a finite alphabet is deterministic linear. -/
public theorem is_DetLinear_of_is_kTurnDPDA_one {L : Language T}
    (h : is_kTurnDPDA 1 L) : is_DetLinear L :=
  ⟨1, is_DetLinear_k_one_of_is_kTurnDPDA_one h⟩

end LanguageLevel

end