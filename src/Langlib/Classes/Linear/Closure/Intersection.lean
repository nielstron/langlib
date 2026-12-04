module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Examples.AnBmCm
public import Langlib.Examples.AnBnCm
public import Langlib.Examples.AnBnCn
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.ContextFree.Closure.Intersection
import Langlib.Classes.ContextFree.Examples.AnBnCn
import Langlib.Classes.Linear.Basics.Map
import Langlib.Classes.Linear.Closure.Reverse
import Langlib.Classes.Linear.Inclusion.ContextFree
import Langlib.Classes.Linear.Pumping.Spine
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
@[expose]
public section

/-! # Linear languages are not closed under intersection

The languages `lang_eq_any = {aⁿbⁿcᵐ | n, m ∈ ℕ}` and `lang_any_eq = {aⁿbᵐcᵐ | n, m ∈ ℕ}` over
`Fin 3` are both linear, whereas their intersection `lang_eq_eq = {aⁿbⁿcⁿ | n ∈ ℕ}` is not even
context-free (`notCF_lang_eq_eq`), hence not linear (`is_CF_of_is_Linear`). Transporting along
any embedding `Fin 3 ↪ T` proves non-closure of `Linear` under intersection over every alphabet
with at least 3 symbols.
-/

open Language

variable {T : Type}

@[reducible]
private def eqAnyGrammar : grammar (Fin 3) where
  nt := Bool
  initial := false
  rules := [
    ⟨[], false, [], [symbol.nonterminal false, symbol.terminal c_]⟩,
    ⟨[], false, [], [symbol.nonterminal true]⟩,
    ⟨[], true, [], [symbol.terminal a_, symbol.nonterminal true, symbol.terminal b_]⟩,
    ⟨[], true, [], []⟩
  ]

private lemma eqAnyGrammar_linear : grammar_linear eqAnyGrammar := by
  intro r hr
  simp only [eqAnyGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, Or.inr ⟨[], false, [c_], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[], true, [], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[a_], true, [b_], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inl (fun _ hx => nomatch hx)⟩

private def EqAnySemantics : Bool → List (Fin 3) → Prop
  | true, w => ∃ n : ℕ, w = List.replicate n a_ ++ List.replicate n b_
  | false, w => w ∈ lang_eq_any

private lemma spine_eqAny_sound :
    ∀ {B : Bool} {w : List (Fin 3)}, Spine eqAnyGrammar B w → EqAnySemantics B w
  | B, _, Spine.last _ m hr => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 3) (N := Bool)) :=
        fun _ _ hab => by injection hab
      simp only [eqAnyGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal false : symbol (Fin 3) Bool) ∈ m.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal true : symbol (Fin 3) Bool) ∈ m.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal true : symbol (Fin 3) Bool) ∈ m.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ hB _ hout
        subst hB
        have hm : m = [] := hinj.list_map hout
        subst hm
        exact ⟨0, rfl⟩
  | B, _, Spine.cons _ C u v m hr rest => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 3) (N := Bool)) :=
        fun _ _ hab => by injection hab
      have ih := spine_eqAny_sound rest
      simp only [eqAnyGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal false] ++
              ([c_] : List (Fin 3)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := eqAnyGrammar) hout'
        subst hC
        have hu' : u = [] := hinj.list_map hu
        have hv' : v = [c_] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨n, k, rfl⟩ := ih
        refine ⟨n, k + 1, ?_⟩
        rw [List.replicate_succ']
        simp [List.append_assoc]
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([] : List (Fin 3)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := eqAnyGrammar) hout'
        subst hC
        have hu' : u = [] := hinj.list_map hu
        have hv' : v = [] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n, 0, by simp⟩
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([a_] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([b_] : List (Fin 3)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := eqAnyGrammar) hout'
        subst hC
        have hu' : u = [a_] := hinj.list_map hu
        have hv' : v = [b_] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨n, rfl⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal C : symbol (Fin 3) Bool) ∈
            ([] : List (symbol (Fin 3) Bool)) := by
          rw [← hout]
          simp
        cases hmem

private def buildSpineTrue :
    ∀ n : ℕ, Spine eqAnyGrammar true (List.replicate n a_ ++ List.replicate n b_)
  | 0 => Spine.last (g := eqAnyGrammar) true [] (by simp [eqAnyGrammar])
  | n + 1 => by
      have hsub := buildSpineTrue n
      have hrule :
          (⟨[], true, [],
            ([a_] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([b_] : List (Fin 3)).map symbol.terminal⟩ : grule (Fin 3) Bool) ∈
            eqAnyGrammar.rules := by
        simp [eqAnyGrammar]
      have hword :
          [a_] ++ (List.replicate n a_ ++ List.replicate n b_) ++ [b_] =
            List.replicate (n + 1) a_ ++ List.replicate (n + 1) b_ := by
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact hword ▸ Spine.cons (g := eqAnyGrammar) true true [a_] [b_] _ hrule hsub

private def buildSpineFalse (n : ℕ) :
    ∀ m : ℕ,
      Spine eqAnyGrammar false
        (List.replicate n a_ ++ List.replicate n b_ ++ List.replicate m c_)
  | 0 => by
      have htrue := buildSpineTrue n
      have hrule :
          (⟨[], false, [],
            ([] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([] : List (Fin 3)).map symbol.terminal⟩ : grule (Fin 3) Bool) ∈
            eqAnyGrammar.rules := by
        simp [eqAnyGrammar]
      simpa using Spine.cons (g := eqAnyGrammar) false true [] [] _ hrule htrue
  | m + 1 => by
      have hsub := buildSpineFalse n m
      have hrule :
          (⟨[], false, [],
            ([] : List (Fin 3)).map symbol.terminal ++ [symbol.nonterminal false] ++
              ([c_] : List (Fin 3)).map symbol.terminal⟩ : grule (Fin 3) Bool) ∈
            eqAnyGrammar.rules := by
        simp [eqAnyGrammar]
      have hword :
          [] ++ (List.replicate n a_ ++ List.replicate n b_ ++ List.replicate m c_) ++ [c_] =
            List.replicate n a_ ++ List.replicate n b_ ++ List.replicate (m + 1) c_ := by
        rw [List.replicate_succ']
        simp [List.append_assoc]
      exact hword ▸ Spine.cons (g := eqAnyGrammar) false false [] [c_] _ hrule hsub

/-- `{aⁿbⁿcᵐ | n, m ∈ ℕ}` over `Fin 3` is linear. -/
public theorem lang_eq_any_is_Linear : is_Linear lang_eq_any := by
  refine ⟨eqAnyGrammar, eqAnyGrammar_linear, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨sp⟩ := exists_spine eqAnyGrammar_linear hw
    exact spine_eqAny_sound sp
  · rintro ⟨n, m, rfl⟩
    exact (buildSpineFalse n m).derives

private def swapAC : Fin 3 → Fin 3
  | 0 => c_
  | 1 => b_
  | 2 => a_

private lemma lang_any_eq_eq_map_reverse :
    lang_any_eq = Language.map swapAC lang_eq_any.reverse := by
  ext w
  constructor
  · rintro ⟨n, m, rfl⟩
    refine ⟨List.replicate n c_ ++ List.replicate m b_ ++ List.replicate m a_, ?_, ?_⟩
    · change (List.replicate n c_ ++ List.replicate m b_ ++ List.replicate m a_).reverse ∈
        lang_eq_any
      refine ⟨m, n, ?_⟩
      simp [List.reverse_append, List.append_assoc]
    · simp only [List.map_append, List.map_replicate]
      rfl
  · rintro ⟨u, hu, rfl⟩
    change u.reverse ∈ lang_eq_any at hu
    obtain ⟨m, n, hrev⟩ := hu
    have hu_eq : u = List.replicate n c_ ++ List.replicate m b_ ++ List.replicate m a_ := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_append, List.append_assoc] using this
    rw [hu_eq]
    refine ⟨n, m, ?_⟩
    simp only [List.map_append, List.map_replicate]
    rfl

/-- `{aⁿbᵐcᵐ | n, m ∈ ℕ}` over `Fin 3` is linear. -/
public theorem lang_any_eq_is_Linear : is_Linear lang_any_eq := by
  rw [lang_any_eq_eq_map_reverse]
  exact is_Linear_map (is_Linear_reverse lang_eq_any_is_Linear) swapAC

/-- `{aⁿbⁿcⁿ | n ∈ ℕ}` over `Fin 3` is not linear. -/
public theorem lang_eq_eq_not_is_Linear : ¬ is_Linear lang_eq_eq :=
  fun h => notCF_lang_eq_eq (is_CF_of_is_Linear h)

private lemma lang_eq_any_inter_lang_any_eq :
    lang_eq_any ⊓ lang_any_eq = lang_eq_eq := by
  ext w
  exact ⟨lang_eq_eq_of_intersection, intersection_of_lang_eq_eq⟩

private lemma map_inf_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    (L₁ L₂ : Language α) :
    Language.map f (L₁ ⊓ L₂) = Language.map f L₁ ⊓ Language.map f L₂ := by
  ext w
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩
  · rintro ⟨⟨v₁, hv₁, hmap₁⟩, ⟨v₂, hv₂, hmap₂⟩⟩
    have heq : v₁ = v₂ := (List.map_injective_iff.mpr hf) (hmap₁.trans hmap₂.symm)
    subst heq
    exact ⟨v₁, ⟨hv₁, hv₂⟩, hmap₁⟩

/-- Over any alphabet with at least 3 elements, there exist two linear languages whose
intersection is not linear. -/
public theorem exists_Linear_inter_not_Linear (e : Fin 3 ↪ T) :
    ∃ L₁ L₂ : Language T, is_Linear L₁ ∧ is_Linear L₂ ∧ ¬ is_Linear (L₁ ⊓ L₂) := by
  refine ⟨Language.map e lang_eq_any, Language.map e lang_any_eq,
    is_Linear_map lang_eq_any_is_Linear e, is_Linear_map lang_any_eq_is_Linear e, ?_⟩
  intro hInter
  rw [← map_inf_injective e.injective, lang_eq_any_inter_lang_any_eq] at hInter
  exact lang_eq_eq_not_is_Linear (is_Linear_of_map_injective e.injective hInter)

/-- Linear languages are **not** closed under intersection over any alphabet with at least
3 elements. -/
public theorem Linear_not_closedUnderIntersection (e : Fin 3 ↪ T) :
    ¬ ClosedUnderIntersection (@is_Linear T) := by
  intro hclosed
  obtain ⟨L₁, L₂, h₁, h₂, hnot⟩ := exists_Linear_inter_not_Linear e
  exact hnot (hclosed L₁ L₂ h₁ h₂)

/-- Linear languages are not closed under intersection over any finite alphabet with at least
3 elements. -/
public theorem Linear_not_closedUnderIntersection_of_card [Fintype T]
    (hT : 3 ≤ Fintype.card T) : ¬ ClosedUnderIntersection (@is_Linear T) :=
  Linear_not_closedUnderIntersection
    ((Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding)

end
