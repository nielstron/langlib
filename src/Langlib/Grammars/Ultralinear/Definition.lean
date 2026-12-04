module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Definition
public import Langlib.Classes.Linear.Definition
public import Langlib.Grammars.Unrestricted.FiniteNonterminals
import Mathlib.Data.Fin.Basic
@[expose]
public section

/-! # Ultralinear Grammars (Ginsburg & Spanier, 1966)

An unrestricted context-free grammar `g` is **ultralinear of rank `k`**
(`grammar_ultralinear_rank k g`) if there exists a rank assignment
`rank : g.nt → Fin (k + 1)` such that every production `A → α` in `g.rules` either:
1. has linear output (at most one nonterminal) whose nonterminal (if any) has
   `rank B ≤ rank A`, or
2. replaces `A` by an arbitrary string `α` in which **every** nonterminal `B`
   has strictly smaller rank `rank B < rank A`.

A grammar is **ultralinear** (`grammar_ultralinear g`) if it is ultralinear of
some finite rank `k`. Rank `0` coincides exactly with `grammar_linear`.

## Main declarations

- `grammar_ultralinear_rank`
- `grammar_ultralinear`
- `grammar_ultralinear_rank_zero_iff`
- `grammar_ultralinear_rank_mono`
- `restrictGrammar_ultralinear_rank`
- `restrictGrammar_linear`
-/

variable {T : Type}

/-- An unrestricted grammar is **ultralinear of rank `k`** (Ginsburg & Spanier, 1966)
if it is context-free and admits a rank `g.nt → Fin (k + 1)` under which every rule is
either linear with non-increasing rank or arbitrary with strictly decreasing rank on
all RHS nonterminals. -/
public def grammar_ultralinear_rank (k : ℕ) (g : grammar T) : Prop :=
  grammar_context_free g ∧
    ∃ rank : g.nt → Fin (k + 1), ∀ r ∈ g.rules,
      (linear_output r.output_string ∧
        ∀ B, symbol.nonterminal B ∈ r.output_string → rank B ≤ rank r.input_N) ∨
      (∀ B, symbol.nonterminal B ∈ r.output_string → rank B < rank r.input_N)

/-- An unrestricted grammar is **ultralinear** if it is ultralinear of some finite rank `k`. -/
public def grammar_ultralinear (g : grammar T) : Prop :=
  ∃ k : ℕ, grammar_ultralinear_rank k g

/-- Every ultralinear grammar of rank `k` is context-free. -/
public theorem grammar_ultralinear_rank_imp_context_free {k : ℕ} {g : grammar T}
    (hg : grammar_ultralinear_rank k g) : grammar_context_free g :=
  hg.1

/-- Every ultralinear grammar is context-free. -/
public theorem grammar_ultralinear_imp_context_free {g : grammar T}
    (hg : grammar_ultralinear g) : grammar_context_free g := by
  obtain ⟨k, hk⟩ := hg
  exact hk.1

/-- Ultralinear rank is monotone in `k`. -/
public theorem grammar_ultralinear_rank_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {g : grammar T}
    (hg : grammar_ultralinear_rank k₁ g) : grammar_ultralinear_rank k₂ g := by
  obtain ⟨hcf, rank, hrules⟩ := hg
  refine ⟨hcf, fun A => ⟨(rank A).val, Nat.lt_of_lt_of_le (rank A).isLt (Nat.add_le_add_right hk 1)⟩, ?_⟩
  intro r hr
  rcases hrules r hr with ⟨hlin, hle⟩ | hlt
  · left
    exact ⟨hlin, fun B hB => hle B hB⟩
  · right
    exact fun B hB => hlt B hB

/-- Ultralinear grammars of rank `0` are precisely linear grammars. -/
public theorem grammar_ultralinear_rank_zero_iff {g : grammar T} :
    grammar_ultralinear_rank 0 g ↔ grammar_linear g := by
  constructor
  · rintro ⟨hcf, rank, hrules⟩ r hr
    obtain ⟨hL, hR⟩ := hcf r hr
    refine ⟨hL, hR, ?_⟩
    rcases hrules r hr with ⟨hlin, _⟩ | hlt
    · exact hlin
    · left
      intro x hx
      cases x with
      | terminal t => exact ⟨t, rfl⟩
      | nonterminal B =>
          exfalso
          have hltB := hlt B hx
          have h0 : (rank B).val < 1 := (rank B).isLt
          have h1 : (rank r.input_N).val < 1 := (rank r.input_N).isLt
          omega
  · intro hlin
    refine ⟨fun r hr => ⟨(hlin r hr).1, (hlin r hr).2.1⟩, fun _ => 0, ?_⟩
    intro r hr
    exact Or.inl ⟨(hlin r hr).2.2, fun _ _ => le_rfl⟩

/-- Every linear grammar is ultralinear. -/
public theorem grammar_linear_imp_ultralinear {g : grammar T}
    (hg : grammar_linear g) : grammar_ultralinear g :=
  ⟨0, grammar_ultralinear_rank_zero_iff.mpr hg⟩

/-- `restrictSym` preserves `linear_output`. -/
public lemma linear_output_map_restrictSym (g : grammar T) {s : List (symbol T g.nt)}
    (hs : linear_output s) : linear_output (s.map (restrictSym g)) := by
  rcases hs with hterm | ⟨u, B, v, rfl⟩
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, rfl⟩ := hterm y hy
    exact ⟨t, rfl⟩
  · right
    refine ⟨u, restrictNT g B, v, ?_⟩
    have hcomp : restrictSym g ∘ (symbol.terminal : T → symbol T g.nt) =
        (symbol.terminal : T → symbol T (UsedNT g)) := by
      funext t; rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, restrictSym, hcomp]

/-- Restricting a grammar to its used nonterminals preserves ultralinear rank `k`. -/
public theorem restrictGrammar_ultralinear_rank {k : ℕ} {g : grammar T}
    (hg : grammar_ultralinear_rank k g) :
    grammar_ultralinear_rank k (restrictGrammar g) := by
  obtain ⟨hcf, rank, hrules⟩ := hg
  refine ⟨?_, fun u => rank u.1, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, hL, _, hR, _⟩ := restrictGrammar_rule_mem hr'
    obtain ⟨hrL, hrR⟩ := hcf r hr
    exact ⟨by simp [hL, hrL], by simp [hR, hrR]⟩
  · intro r' hr'
    obtain ⟨r, hr, _, hN, _, hOut⟩ := restrictGrammar_rule_mem hr'
    have hN_used : r.input_N ∈ usedNTs g :=
      ruleNT_mem_usedNTs hr (inputN_mem_ruleNTs r)
    have hN_val : r'.input_N.1 = r.input_N := by
      rw [hN, restrictNT_of_mem hN_used]
    have hB_mem : ∀ B' : UsedNT g, symbol.nonterminal B' ∈ r'.output_string →
        ∃ B : g.nt, symbol.nonterminal B ∈ r.output_string ∧ B'.1 = B := by
      intro B' hB'
      rw [hOut, List.mem_map] at hB'
      obtain ⟨sym, hsym, heq⟩ := hB'
      cases sym with
      | terminal t => simp [restrictSym] at heq
      | nonterminal B =>
          simp only [restrictSym, symbol.nonterminal.injEq] at heq
          have hB_used : B ∈ usedNTs g := allNTsUsed_of_rule_output hr B hsym
          refine ⟨B, hsym, ?_⟩
          rw [← heq, restrictNT_of_mem hB_used]
    rcases hrules r hr with ⟨hlin, hle⟩ | hlt
    · left
      refine ⟨hOut ▸ linear_output_map_restrictSym g hlin, fun B' hB' => ?_⟩
      obtain ⟨B, hB, hval⟩ := hB_mem B' hB'
      simpa [hval, hN_val] using hle B hB
    · right
      intro B' hB'
      obtain ⟨B, hB, hval⟩ := hB_mem B' hB'
      simpa [hval, hN_val] using hlt B hB

/-- Restricting a grammar to its used nonterminals preserves linearity. -/
public theorem restrictGrammar_linear {g : grammar T}
    (hg : grammar_linear g) : grammar_linear (restrictGrammar g) :=
  grammar_ultralinear_rank_zero_iff.mp
    (restrictGrammar_ultralinear_rank (grammar_ultralinear_rank_zero_iff.mpr hg))

end
