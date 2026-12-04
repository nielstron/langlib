module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.Linear.Pumping.Spine
@[expose]
public section

/-! # Linear languages are closed under string homomorphism

Replacing every terminal `a` in the rules of a linear grammar by `(h a).map symbol.terminal`
preserves the at-most-one-nonterminal condition (`linear_output`) and maps derivations along
`List.flatMap h`. Consequently, linear languages are closed under arbitrary (and hence also
ε-free) string homomorphisms.
-/

open Language

section grammar_homomorphism

variable {T₁ T₂ : Type}

/-- Apply a string homomorphism to a grammar symbol, keeping nonterminals fixed. -/
public def linear_hom_symbol {N : Type} (h : T₁ → List T₂) : symbol T₁ N → List (symbol T₂ N)
  | symbol.terminal a => (h a).map symbol.terminal
  | symbol.nonterminal A => [symbol.nonterminal A]

/-- Apply a string homomorphism to every symbol in an unrestricted grammar rule. -/
public def linear_hom_grule {N : Type} (h : T₁ → List T₂) (r : grule T₁ N) : grule T₂ N :=
  ⟨r.input_L.flatMap (linear_hom_symbol h), r.input_N,
   r.input_R.flatMap (linear_hom_symbol h), r.output_string.flatMap (linear_hom_symbol h)⟩

/-- Apply a string homomorphism to every rule of an unrestricted grammar. -/
@[reducible]
public def linear_hom_grammar (g : grammar T₁) (h : T₁ → List T₂) : grammar T₂ where
  nt := g.nt
  initial := g.initial
  rules := g.rules.map (linear_hom_grule h)

private lemma hom_symbol_map_terminal {N : Type} (h : T₁ → List T₂) :
    ∀ u : List T₁,
      (u.map (symbol.terminal (N := N))).flatMap (linear_hom_symbol h) =
        (u.flatMap h).map symbol.terminal
  | [] => rfl
  | a :: u => by
      simp [linear_hom_symbol, List.flatMap_cons, List.map_append, hom_symbol_map_terminal h u]

/-- Applying `linear_hom_symbol h` via `flatMap` preserves `linear_output`. -/
public theorem linear_output_hom {N : Type} (h : T₁ → List T₂)
    {s : List (symbol T₁ N)} (hs : linear_output s) :
    linear_output (s.flatMap (linear_hom_symbol h)) := by
  rcases hs with hterm | ⟨u, B, v, rfl⟩
  · left
    intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, rfl⟩ := hterm y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hxy
    exact ⟨b, rfl⟩
  · right
    refine ⟨u.flatMap h, B, v.flatMap h, ?_⟩
    simp [List.flatMap_append, linear_hom_symbol, hom_symbol_map_terminal]

/-- Applying a string homomorphism to a linear grammar produces a linear grammar. -/
public theorem hom_grammar_linear {g : grammar T₁} (hg : grammar_linear g)
    (h : T₁ → List T₂) : grammar_linear (linear_hom_grammar g h) := by
  intro r hr
  change r ∈ List.map (linear_hom_grule h) g.rules at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hL, hR, hout⟩ := hg r₀ hr₀
  refine ⟨?_, ?_, linear_output_hom h hout⟩
  · change r₀.input_L.flatMap (linear_hom_symbol h) = []
    rw [hL]
    rfl
  · change r₀.input_R.flatMap (linear_hom_symbol h) = []
    rw [hR]
    rfl

private def spine_map_hom {g : grammar T₁} (h : T₁ → List T₂) :
    {B : g.nt} → {w : List T₁} → Spine g B w →
      Spine (linear_hom_grammar g h) B (w.flatMap h)
  | _, _, Spine.last B m hr =>
      Spine.last (g := linear_hom_grammar g h) B (m.flatMap h) (by
        change _ ∈ List.map (linear_hom_grule h) g.rules
        refine List.mem_map.mpr ⟨_, hr, ?_⟩
        simp [linear_hom_grule, hom_symbol_map_terminal])
  | _, _, Spine.cons B C u v m hr rest => by
      have hsub := spine_map_hom h rest
      have hrule :
          (⟨[], B, [],
            List.map symbol.terminal (u.flatMap h) ++ [symbol.nonterminal C] ++
              List.map symbol.terminal (v.flatMap h)⟩ : grule T₂ g.nt) ∈
            (linear_hom_grammar g h).rules := by
        change _ ∈ List.map (linear_hom_grule h) g.rules
        refine List.mem_map.mpr ⟨_, hr, ?_⟩
        simp [linear_hom_grule, List.flatMap_append, linear_hom_symbol, hom_symbol_map_terminal]
      have hword : (u ++ m ++ v).flatMap h = u.flatMap h ++ m.flatMap h ++ v.flatMap h := by
        simp [List.flatMap_append, List.append_assoc]
      exact hword ▸
        Spine.cons (g := linear_hom_grammar g h) B C (u.flatMap h) (v.flatMap h) (m.flatMap h) hrule hsub

private lemma spine_reflect_hom {g : grammar T₁} (hg : grammar_linear g)
    (h : T₁ → List T₂) :
    ∀ {B : g.nt} {w : List T₂},
      Spine (linear_hom_grammar g h) B w →
      ∃ v : List T₁, w = v.flatMap h ∧ Nonempty (Spine g B v)
  | _, _, Spine.last B m' hr => by
      have hinj : Function.Injective (symbol.terminal (T := T₂) (N := g.nt)) :=
        fun _ _ hab => by injection hab
      change _ ∈ List.map (linear_hom_grule h) g.rules at hr
      obtain ⟨r₀, hr₀, heq⟩ := List.mem_map.mp hr
      obtain ⟨hL, hR, hout⟩ := hg r₀ hr₀
      have hN : r₀.input_N = B := congrArg grule.input_N heq
      have hout_eq : r₀.output_string.flatMap (linear_hom_symbol h) = m'.map symbol.terminal :=
        congrArg grule.output_string heq
      rcases hout with hterm | ⟨u, C, v, hstep⟩
      · obtain ⟨m, hm⟩ := eq_map_terminal_of_all_terminal (g := g) hterm
        rw [hm, hom_symbol_map_terminal] at hout_eq
        have hm' : m.flatMap h = m' := hinj.list_map hout_eq
        have hr₀' : (⟨[], B, [], m.map symbol.terminal⟩ : grule T₁ g.nt) ∈ g.rules := by
          cases r₀
          simp_all
        exact ⟨m, hm'.symm, ⟨Spine.last (g := g) B m hr₀'⟩⟩
      · exfalso
        rw [hstep] at hout_eq
        simp only [List.flatMap_append, hom_symbol_map_terminal, List.flatMap_cons,
          List.flatMap_nil, linear_hom_symbol, List.append_nil] at hout_eq
        have hmem : (symbol.nonterminal C : symbol T₂ g.nt) ∈ m'.map symbol.terminal := by
          rw [← hout_eq]
          simp
        simp [List.mem_map] at hmem
  | _, _, Spine.cons B C u' v' m' hr rest => by
      have hinj : Function.Injective (symbol.terminal (T := T₂) (N := g.nt)) :=
        fun _ _ hab => by injection hab
      change _ ∈ List.map (linear_hom_grule h) g.rules at hr
      obtain ⟨r₀, hr₀, heq⟩ := List.mem_map.mp hr
      obtain ⟨hL, hR, hout⟩ := hg r₀ hr₀
      have hN : r₀.input_N = B := congrArg grule.input_N heq
      have hout_eq :
          r₀.output_string.flatMap (linear_hom_symbol h) =
            u'.map symbol.terminal ++ [symbol.nonterminal C] ++ v'.map symbol.terminal :=
        congrArg grule.output_string heq
      rcases hout with hterm | ⟨u, C₀, v, hstep⟩
      · exfalso
        obtain ⟨m, hm⟩ := eq_map_terminal_of_all_terminal (g := g) hterm
        rw [hm, hom_symbol_map_terminal] at hout_eq
        have hmem : (symbol.nonterminal C : symbol T₂ g.nt) ∈
            (m.flatMap h).map symbol.terminal := by
          rw [hout_eq]
          simp
        simp [List.mem_map] at hmem
      · rw [hstep] at hout_eq
        simp only [List.flatMap_append, hom_symbol_map_terminal, List.flatMap_cons,
          List.flatMap_nil, linear_hom_symbol, List.append_nil] at hout_eq
        obtain ⟨hu, hC, hv⟩ :=
          eq_of_terminal_sandwich (g := linear_hom_grammar g h) hout_eq
        subst hC
        have hu' : u' = u.flatMap h := hinj.list_map hu
        have hv' : v' = v.flatMap h := hinj.list_map hv
        obtain ⟨m, hm, ⟨sp_rest⟩⟩ := spine_reflect_hom hg h rest
        have hr₀' :
            (⟨[], B, [],
              u.map symbol.terminal ++ [symbol.nonterminal C] ++
                v.map symbol.terminal⟩ : grule T₁ g.nt) ∈ g.rules := by
          cases r₀
          simp_all
        refine ⟨u ++ m ++ v, ?_, ⟨Spine.cons (g := g) B C u v m hr₀' sp_rest⟩⟩
        rw [hu', hv', hm]
        simp [List.flatMap_append]

private lemma mem_prod_singleton_words_iff (h : T₁ → List T₂) :
    ∀ (v : List T₁) (w : List T₂),
      w ∈ (v.map fun a => ({h a} : Language T₂)).prod ↔ w = v.flatMap h
  | [], w => by
      change w ∈ ({[]} : Language T₂) ↔ w = []
      rfl
  | a :: v, w => by
      constructor
      · intro hw
        rw [show (List.map (fun x => ({h x} : Language T₂)) (a :: v)).prod =
            ({h a} : Language T₂) * (List.map (fun x => ({h x} : Language T₂)) v).prod by rfl,
          Language.mul_def] at hw
        rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have hw₁' : w₁ = h a := Set.mem_singleton_iff.mp hw₁
        have hw₂' := (mem_prod_singleton_words_iff h v w₂).mp hw₂
        simp [hw₁', hw₂']
      · rintro rfl
        rw [show (List.map (fun x => ({h x} : Language T₂)) (a :: v)).prod =
            ({h a} : Language T₂) * (List.map (fun x => ({h x} : Language T₂)) v).prod by rfl,
          Language.mul_def]
        exact ⟨h a, Set.mem_singleton _, v.flatMap h,
          (mem_prod_singleton_words_iff h v _).mpr rfl, rfl⟩

/-- Characterisation of `Language.homomorphicImage` via `List.flatMap`. -/
public theorem mem_homomorphicImage_iff (L : Language T₁) (h : T₁ → List T₂) (w : List T₂) :
    w ∈ L.homomorphicImage h ↔ ∃ v ∈ L, w = v.flatMap h := by
  constructor
  · rintro ⟨v, hv, hw⟩
    exact ⟨v, hv, (mem_prod_singleton_words_iff h v w).mp hw⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (mem_prod_singleton_words_iff h v _).mpr rfl⟩

/-- The homomorphic grammar generates the homomorphic image of the original linear grammar's
language. -/
public theorem hom_grammar_language_linear {g : grammar T₁} (hg : grammar_linear g)
    (h : T₁ → List T₂) :
    grammar_language (linear_hom_grammar g h) = (grammar_language g).homomorphicImage h := by
  ext w
  rw [mem_homomorphicImage_iff]
  constructor
  · intro hw
    obtain ⟨sp⟩ := exists_spine (hom_grammar_linear hg h) hw
    obtain ⟨v, rfl, ⟨sp_v⟩⟩ := spine_reflect_hom hg h sp
    exact ⟨v, sp_v.derives, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨sp⟩ := exists_spine hg hv
    exact (spine_map_hom h sp).derives

/-- Linear languages are closed under arbitrary string homomorphisms over any alphabets. -/
public theorem is_Linear_homomorphicImage (L : Language T₁) (h : T₁ → List T₂)
    (hL : is_Linear L) : is_Linear (L.homomorphicImage h) := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨linear_hom_grammar g h, hom_grammar_linear hg h, hom_grammar_language_linear hg h⟩

/-- Linear languages are closed under ε-free string homomorphisms over any alphabets. -/
public theorem is_Linear_epsFreeHomomorphicImage (L : Language T₁) (h : T₁ → List T₂)
    (_heps : IsEpsFreeHomomorphism h) (hL : is_Linear L) :
    is_Linear (L.homomorphicImage h) :=
  is_Linear_homomorphicImage L h hL

end grammar_homomorphism

/-- Linear languages are closed under string homomorphism. -/
public theorem Linear_closedUnderHomomorphism : ClosedUnderHomomorphism is_Linear :=
  fun L h hL => is_Linear_homomorphicImage L h hL

/-- Linear languages are closed under ε-free string homomorphism. -/
public theorem Linear_closedUnderEpsFreeHomomorphism :
    ClosedUnderEpsFreeHomomorphism is_Linear :=
  fun L h heps hL => is_Linear_epsFreeHomomorphicImage L h heps hL

end
