module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
public import Langlib.Classes.Linear.Closure.Union
public import Langlib.Utilities.ClosurePredicates
@[expose]
public section

/-! # Ultralinear Languages Are Closed Under Union

Given `g₁` of ultralinear rank `k₁` and `g₂` of ultralinear rank `k₂`, the standard
`union_grammar g₁ g₂` has ultralinear rank `max k₁ k₂` by assigning the fresh start
nonterminal `none` the top rank `max k₁ k₂`.
-/

variable {T : Type}

private lemma linear_output_lift_str {N₁ N₂ : Type} (f : N₁ → N₂)
    {s : List (symbol T N₁)} (hs : linear_output s) :
    linear_output (lift_string_ f s) := by
  rcases hs with hs | ⟨u, B, v, rfl⟩
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, rfl⟩ := hs y hy
    exact ⟨t, rfl⟩
  · right
    refine ⟨u, f B, v, ?_⟩
    simp only [lift_string_, List.map_append, List.map_cons, List.map_nil,
      List.map_map, lift_symbol_]
    rw [show (lift_symbol_ f ∘ (symbol.terminal : T → symbol T N₁)) =
      (symbol.terminal : T → symbol T N₂) by funext t; rfl]

private lemma mem_nonterminal_lift_string_ {N₁ N₂ : Type} {f : N₁ → N₂}
    {s : List (symbol T N₁)} {Y : N₂}
    (hY : symbol.nonterminal Y ∈ lift_string_ f s) :
    ∃ B : N₁, Y = f B ∧ symbol.nonterminal B ∈ s := by
  unfold lift_string_ at hY
  obtain ⟨sym, hsym, heq⟩ := List.mem_map.mp hY
  cases sym with
  | terminal t => simp [lift_symbol_] at heq
  | nonterminal B =>
      simp only [lift_symbol_, symbol.nonterminal.injEq] at heq
      exact ⟨B, heq.symm, hsym⟩

/-- `union_grammar g₁ g₂` has ultralinear rank `max k₁ k₂`. -/
public theorem union_grammar_ultralinear_rank {k₁ k₂ : ℕ} {g₁ g₂ : grammar T}
    (h₁ : grammar_ultralinear_rank k₁ g₁) (h₂ : grammar_ultralinear_rank k₂ g₂) :
    grammar_ultralinear_rank (max k₁ k₂) (union_grammar g₁ g₂) := by
  obtain ⟨hcf₁, rank₁, hr₁⟩ := h₁
  obtain ⟨hcf₂, rank₂, hr₂⟩ := h₂
  let rankU : (union_grammar g₁ g₂).nt → Fin (max k₁ k₂ + 1)
    | none => ⟨max k₁ k₂, Nat.lt_succ_self _⟩
    | some (Sum.inl A) => ⟨(rank₁ A).val, by have := (rank₁ A).isLt; omega⟩
    | some (Sum.inr B) => ⟨(rank₂ B).val, by have := (rank₂ B).isLt; omega⟩
  have hcf_and_rank : ∀ r ∈ (union_grammar g₁ g₂).rules,
      (r.input_L = [] ∧ r.input_R = []) ∧
      ((linear_output r.output_string ∧
        ∀ X, symbol.nonterminal X ∈ r.output_string → rankU X ≤ rankU r.input_N) ∨
       (∀ X, symbol.nonterminal X ∈ r.output_string → rankU X < rankU r.input_N)) := by
    intro r hr
    change r ∈
      (⟨[], none, [], [symbol.nonterminal (some (Sum.inl g₁.initial))]⟩ ::
        ⟨[], none, [], [symbol.nonterminal (some (Sum.inr g₂.initial))]⟩ ::
        List.map (lift_rule_ (some ∘ Sum.inl)) g₁.rules ++
          List.map (lift_rule_ (some ∘ Sum.inr)) g₂.rules) at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨⟨rfl, rfl⟩, Or.inl ⟨Or.inr ⟨[], _, [], rfl⟩, ?_⟩⟩
      intro X hX
      have hX_eq := List.mem_singleton.mp hX
      injection hX_eq with hX_eq
      subst hX_eq
      show (rank₁ g₁.initial).val ≤ max k₁ k₂
      have := (rank₁ g₁.initial).isLt; omega
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨⟨rfl, rfl⟩, Or.inl ⟨Or.inr ⟨[], _, [], rfl⟩, ?_⟩⟩
      intro X hX
      have hX_eq := List.mem_singleton.mp hX
      injection hX_eq with hX_eq
      subst hX_eq
      show (rank₂ g₂.initial).val ≤ max k₁ k₂
      have := (rank₂ g₂.initial).isLt; omega
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₁, hr₁_mem, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hL, hR⟩ := hcf₁ r₁ hr₁_mem
      have hctx : (lift_rule_ (Option.some ∘ @Sum.inl g₁.nt g₂.nt) r₁).input_L = [] ∧
                  (lift_rule_ (Option.some ∘ @Sum.inl g₁.nt g₂.nt) r₁).input_R = [] :=
        ⟨by change lift_string_ _ r₁.input_L = []; rw [hL]; rfl,
         by change lift_string_ _ r₁.input_R = []; rw [hR]; rfl⟩
      rcases hr₁ r₁ hr₁_mem with ⟨hlin, hle⟩ | hlt
      · refine ⟨hctx, Or.inl ⟨linear_output_lift_str _ hlin, ?_⟩⟩
        intro X hX
        obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_string_ hX
        exact hle B hB
      · refine ⟨hctx, Or.inr ?_⟩
        intro X hX
        obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_string_ hX
        exact hlt B hB
    · obtain ⟨r₂, hr₂_mem, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hL, hR⟩ := hcf₂ r₂ hr₂_mem
      have hctx : (lift_rule_ (Option.some ∘ @Sum.inr g₁.nt g₂.nt) r₂).input_L = [] ∧
                  (lift_rule_ (Option.some ∘ @Sum.inr g₁.nt g₂.nt) r₂).input_R = [] :=
        ⟨by change lift_string_ _ r₂.input_L = []; rw [hL]; rfl,
         by change lift_string_ _ r₂.input_R = []; rw [hR]; rfl⟩
      rcases hr₂ r₂ hr₂_mem with ⟨hlin, hle⟩ | hlt
      · refine ⟨hctx, Or.inl ⟨linear_output_lift_str _ hlin, ?_⟩⟩
        intro X hX
        obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_string_ hX
        exact hle B hB
      · refine ⟨hctx, Or.inr ?_⟩
        intro X hX
        obtain ⟨B, rfl, hB⟩ := mem_nonterminal_lift_string_ hX
        exact hlt B hB
  exact ⟨fun r hr => (hcf_and_rank r hr).1, rankU, fun r hr => (hcf_and_rank r hr).2⟩

/-- Rank-`k` ultralinear languages are closed under union (at rank `max k₁ k₂`). -/
public theorem is_Ultralinear_rank_union {k₁ k₂ : ℕ} {L₁ L₂ : Language T}
    (h₁ : is_Ultralinear_rank k₁ L₁) (h₂ : is_Ultralinear_rank k₂ L₂) :
    is_Ultralinear_rank (max k₁ k₂) (L₁ + L₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, rfl⟩ := h₂
  exact ⟨union_grammar g₁ g₂, union_grammar_ultralinear_rank hg₁ hg₂,
    grammar_language_union_grammar g₁ g₂⟩

/-- Each fixed-rank slice `is_Ultralinear_rank k` is closed under union. -/
public theorem UltralinearRank_closedUnderUnion (k : ℕ) :
    ClosedUnderUnion (@is_Ultralinear_rank T k) := by
  intro L₁ L₂ h₁ h₂
  simpa using is_Ultralinear_rank_union h₁ h₂

/-- Ultralinear languages are closed under union. -/
public theorem is_Ultralinear_union {L₁ L₂ : Language T}
    (h₁ : is_Ultralinear L₁) (h₂ : is_Ultralinear L₂) :
    is_Ultralinear (L₁ + L₂) := by
  obtain ⟨k₁, hk₁⟩ := is_Ultralinear_iff_exists_rank.mp h₁
  obtain ⟨k₂, hk₂⟩ := is_Ultralinear_iff_exists_rank.mp h₂
  exact is_Ultralinear_iff_exists_rank.mpr ⟨max k₁ k₂, is_Ultralinear_rank_union hk₁ hk₂⟩

/-- Ultralinear languages are closed under union (`ClosedUnderUnion`). -/
public theorem Ultralinear_closedUnderUnion : ClosedUnderUnion (@is_Ultralinear T) :=
  fun _ _ h₁ h₂ => is_Ultralinear_union h₁ h₂

end
