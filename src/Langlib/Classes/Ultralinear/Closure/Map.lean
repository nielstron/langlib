module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
public import Langlib.Classes.Linear.Basics.Map
@[expose]
public section

/-! # Ultralinear Languages Under Terminal Maps (Alphabet Renamings)

Relabelling the terminals of a grammar via `map_grammar g f` (`f : T₁ → T₂`) leaves
nonterminals untouched, preserving both `grammar_ultralinear_rank k` and the language
(via `Language.map f`). Consequently:

- `is_Ultralinear_rank_map` / `is_Ultralinear_map`: closed under `Language.map f`.
- `is_Ultralinear_rank_of_map_injective` / `is_Ultralinear_of_map_injective`: reflected
  along injective terminal maps `f : T₁ → T₂`.
-/

open Language List

variable {T₁ T₂ : Type}

private lemma linear_output_map_symbol_fn {N : Type} (f : T₁ → T₂)
    {s : List (symbol T₁ N)} (hs : linear_output s) :
    linear_output (s.map (map_symbol_fn f)) := by
  rcases hs with hterm | ⟨u, C, v, hout⟩
  · left
    intro x hx
    obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, rfl⟩ := hterm sym hsym
    exact ⟨f t, rfl⟩
  · right
    refine ⟨u.map f, C, v.map f, ?_⟩
    have hcomp : (map_symbol_fn f) ∘ (symbol.terminal : T₁ → symbol T₁ N)
               = (symbol.terminal : T₂ → symbol T₂ N) ∘ f := by funext t; rfl
    rw [hout]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, map_symbol_fn, hcomp]

private lemma mem_nonterminal_map_symbol_fn_iff {N : Type} (f : T₁ → T₂)
    {s : List (symbol T₁ N)} {B : N} :
    symbol.nonterminal B ∈ s.map (map_symbol_fn f) ↔ symbol.nonterminal B ∈ s := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    cases x with
    | terminal t => simp [map_symbol_fn] at heq
    | nonterminal C =>
        simp only [map_symbol_fn, symbol.nonterminal.injEq] at heq
        subst heq
        exact hx
  · intro hx
    exact ⟨symbol.nonterminal B, hx, rfl⟩

/-- Terminal relabelling preserves `grammar_ultralinear_rank k`. -/
public theorem map_grammar_ultralinear_rank {k : ℕ} {g : grammar T₁}
    (hg : grammar_ultralinear_rank k g) (f : T₁ → T₂) :
    grammar_ultralinear_rank k (map_grammar g f) := by
  obtain ⟨hcf, rank, hrules⟩ := hg
  refine ⟨?_, rank, ?_⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hL, hR⟩ := hcf r' hr'
    exact ⟨by simp [map_grammar, hL], by simp [map_grammar, hR]⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    rcases hrules r' hr' with ⟨hlin, hle⟩ | hlt
    · left
      refine ⟨linear_output_map_symbol_fn f hlin, ?_⟩
      intro B hB
      exact hle B ((mem_nonterminal_map_symbol_fn_iff f).mp hB)
    · right
      intro B hB
      exact hlt B ((mem_nonterminal_map_symbol_fn_iff f).mp hB)

/-- Reflection of derivations for any context-free grammar under `map_grammar`. -/
public theorem map_grammar_derives_reflect_cf {g : grammar T₁}
    (hcf : grammar_context_free g) (f : T₁ → T₂)
    {z : List (symbol T₂ g.nt)}
    (h : grammar_derives (map_grammar g f) [symbol.nonterminal g.initial] z) :
    ∃ x, z = x.map (map_symbol_fn f) ∧
      grammar_derives g [symbol.nonterminal g.initial] x := by
  induction h with
  | refl => exact ⟨[symbol.nonterminal g.initial], rfl, grammar_deri_self⟩
  | tail _ step ih =>
      obtain ⟨x, rfl, hdx⟩ := ih
      rcases step with ⟨r, hr, U, V, hsrc, htgt⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨hL, hR⟩ := hcf r' hr'
      simp only [map_grammar, hL, hR, List.map_nil, List.append_nil] at hsrc htgt
      obtain ⟨Ux, Vx, hx, hUx, hVx⟩ := map_symbol_fn_eq_sandwich hsrc
      refine ⟨Ux ++ r'.output_string ++ Vx, ?_, ?_⟩
      · rw [htgt, hUx, hVx]; simp [List.map_append]
      · refine grammar_deri_of_deri_tran hdx ?_
        exact ⟨r', hr', Ux, Vx, by rw [hx, hL, hR]; simp, by simp⟩

/-- For any context-free grammar `g`, `map_grammar g f` generates `Language.map f (grammar_language g)`. -/
public theorem map_grammar_language_cf {g : grammar T₁}
    (hcf : grammar_context_free g) (f : T₁ → T₂) :
    grammar_language (map_grammar g f) = Language.map f (grammar_language g) := by
  have hinj : Function.Injective (symbol.terminal (T := T₂) (N := g.nt)) :=
    fun _ _ hab => by injection hab
  have hfe : (map_symbol_fn f) ∘ (symbol.terminal : T₁ → symbol T₁ g.nt)
           = (symbol.terminal : T₂ → symbol T₂ g.nt) ∘ f := funext (fun _ => rfl)
  ext w
  constructor
  · intro hw
    obtain ⟨x, hxw, hdx⟩ := map_grammar_derives_reflect_cf hcf f hw
    have hxterm : ∀ s ∈ x, ∃ t, s = symbol.terminal t := by
      intro s hs
      have hmem : map_symbol_fn f s ∈ List.map symbol.terminal w := hxw ▸ List.mem_map_of_mem hs
      rw [List.mem_map] at hmem
      obtain ⟨t, _, ht⟩ := hmem
      cases s with
      | terminal t' => exact ⟨t', rfl⟩
      | nonterminal n => simp [map_symbol_fn] at ht
    obtain ⟨v, rfl⟩ := eq_map_terminal_of_all hxterm
    have hwv : List.map f v = w := by
      have heq : List.map (symbol.terminal (N := g.nt)) w
               = List.map (symbol.terminal (N := g.nt)) (List.map f v) := by
        rw [hxw, List.map_map, List.map_map, hfe]
      exact (hinj.list_map heq).symm
    exact ⟨v, hdx, hwv⟩
  · rintro ⟨v, hv, rfl⟩
    have hd := map_grammar_derives (g := g) f hv
    show grammar_derives (map_grammar g f) [symbol.nonterminal g.initial]
      (List.map symbol.terminal (List.map f v))
    have h2 : List.map (map_symbol_fn f) (List.map (symbol.terminal (N := g.nt)) v)
            = List.map (symbol.terminal (N := g.nt)) (List.map f v) := by
      rw [List.map_map, List.map_map, hfe]
    rwa [List.map_cons, List.map_nil, map_symbol_fn, h2] at hd

/-- Rank-`k` ultralinear languages are closed under terminal maps `Language.map f`. -/
public theorem is_Ultralinear_rank_map {k : ℕ} {L : Language T₁}
    (hL : is_Ultralinear_rank k L) (f : T₁ → T₂) :
    is_Ultralinear_rank k (Language.map f L) := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨map_grammar g f, map_grammar_ultralinear_rank hg f, map_grammar_language_cf hg.1 f⟩

/-- Ultralinear languages are closed under terminal maps `Language.map f`. -/
public theorem is_Ultralinear_map {L : Language T₁}
    (hL : is_Ultralinear L) (f : T₁ → T₂) :
    is_Ultralinear (Language.map f L) := by
  obtain ⟨k, hk⟩ := is_Ultralinear_iff_exists_rank.mp hL
  exact is_Ultralinear_iff_exists_rank.mpr ⟨k, is_Ultralinear_rank_map hk f⟩

/-- Rank-`k` ultralinearity is reflected along injective terminal maps. -/
public theorem is_Ultralinear_rank_of_map_injective [Nonempty T₁] {k : ℕ} {f : T₁ → T₂}
    (hf : Function.Injective f) {L : Language T₁}
    (h : is_Ultralinear_rank k (Language.map f L)) :
    is_Ultralinear_rank k L := by
  have hg' := is_Ultralinear_rank_map h (Function.invFun f)
  rw [Language.map_map] at hg'
  rwa [show Function.invFun f ∘ f = id from funext (Function.leftInverse_invFun hf),
    Language.map_id] at hg'

/-- Ultralinearity is reflected along injective terminal maps. -/
public theorem is_Ultralinear_of_map_injective [Nonempty T₁] {f : T₁ → T₂}
    (hf : Function.Injective f) {L : Language T₁}
    (h : is_Ultralinear (Language.map f L)) :
    is_Ultralinear L := by
  obtain ⟨k, hk⟩ := is_Ultralinear_iff_exists_rank.mp h
  exact is_Ultralinear_iff_exists_rank.mpr ⟨k, is_Ultralinear_rank_of_map_injective hf hk⟩

end
