module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.ContextFree.Examples.AnBnCmDm
import Langlib.Classes.Linear.Basics.Map
import Langlib.Classes.Linear.Closure.Homomorphism
import Langlib.Classes.Linear.Closure.InverseHomomorphism
import Langlib.Classes.Linear.Examples.AnBnCmDm
import Langlib.Classes.Linear.Pumping.Spine
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # Linear languages are not closed under right quotient

Over `Fin 5`, the languages
* `quotNum5 = { 0ⁿ ++ 1ᵏ ++ 2ᵐ ++ 3ᵐ ++ [4] ++ 1ᵏ ++ 0ⁿ | n, k, m ∈ ℕ }` and
* `quotDen5 = { [4] ++ 1ʳ ++ 0ʳ | r ∈ ℕ }`

are both linear, and their right quotient `quotNum5 / quotDen5` equals
`Language.map Fin.castSucc anbncmdm` (`{0ⁿ1ⁿ2ᵐ3ᵐ}`), because the unique occurrence of `4`
anchors the suffix match and forces `r = k = n`.

Applying the self-synchronizing prefix homomorphism `code5 i = true^(i+1) ++ [false]` into
`Bool` preserves both linearity (`is_Linear_homomorphicImage`) and the quotient, because
`code5 4 = [true, true, true, true, true, false]` can only align at a codeword boundary.
Taking the inverse homomorphic image under `code5 ∘ Fin.castSucc` recovers `anbncmdm`, which is
not linear (`anbncmdm_not_is_Linear`), contradicting `is_Linear_inverseHomomorphicImage`.
Transporting along `Bool ↪ T` yields non-closure over every alphabet with at least 2 symbols.
-/

open Language

variable {T : Type}

/-! ## Step 1: Linear quotient witness over `Fin 5` -/

private def quotNum5 : Language (Fin 5) :=
  fun w => ∃ n k m : ℕ,
    w = List.replicate n 0 ++ List.replicate k 1 ++ List.replicate m 2 ++
          List.replicate m 3 ++ [4] ++ List.replicate k 1 ++ List.replicate n 0

private def quotDen5 : Language (Fin 5) :=
  fun w => ∃ r : ℕ, w = [4] ++ List.replicate r 1 ++ List.replicate r 0

@[reducible]
private def quotNum5Grammar : grammar (Fin 5) where
  nt := Fin 3
  initial := 0
  rules := [
    ⟨[], 0, [], [symbol.terminal 0, symbol.nonterminal 0, symbol.terminal 0]⟩,
    ⟨[], 0, [], [symbol.nonterminal 1]⟩,
    ⟨[], 1, [], [symbol.terminal 1, symbol.nonterminal 1, symbol.terminal 1]⟩,
    ⟨[], 1, [], [symbol.nonterminal 2, symbol.terminal 4]⟩,
    ⟨[], 2, [], [symbol.terminal 2, symbol.nonterminal 2, symbol.terminal 3]⟩,
    ⟨[], 2, [], []⟩
  ]

private lemma quotNum5Grammar_linear : grammar_linear quotNum5Grammar := by
  intro r hr
  simp only [quotNum5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, Or.inr ⟨[0], 0, [0], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[], 1, [], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[1], 1, [1], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[], 2, [4], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[2], 2, [3], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inl (fun _ hx => nomatch hx)⟩

private lemma wrap_replicate_both {α : Type} (a : α) (mid : List α) (n : ℕ) :
    [a] ++ (List.replicate n a ++ mid ++ List.replicate n a) ++ [a] =
      List.replicate (n + 1) a ++ mid ++ List.replicate (n + 1) a := by
  have h1 : [a] ++ List.replicate n a = List.replicate (n + 1) a := by
    simp [List.replicate_succ]
  have h2 : List.replicate n a ++ [a] = List.replicate (n + 1) a :=
    List.replicate_succ'.symm
  calc
    [a] ++ (List.replicate n a ++ mid ++ List.replicate n a) ++ [a]
      = ([a] ++ List.replicate n a) ++ mid ++ (List.replicate n a ++ [a]) := by
          simp only [List.append_assoc]
    _ = List.replicate (n + 1) a ++ mid ++ List.replicate (n + 1) a := by
          rw [h1, h2]

private def buildNum5Stage2 :
    ∀ m : ℕ,
      Spine quotNum5Grammar 2 (List.replicate m (2 : Fin 5) ++ List.replicate m 3)
  | 0 => Spine.last (g := quotNum5Grammar) 2 [] (by simp [quotNum5Grammar])
  | m + 1 => by
      have hsub := buildNum5Stage2 m
      have hrule :
          (⟨[], 2, [],
            ([2] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 2] ++
              ([3] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) (Fin 3)) ∈
            quotNum5Grammar.rules := by
        simp [quotNum5Grammar]
      have hword :
          ([2] : List (Fin 5)) ++ (List.replicate m 2 ++ List.replicate m 3) ++ [3] =
            List.replicate (m + 1) 2 ++ List.replicate (m + 1) 3 := by
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact hword ▸ Spine.cons (g := quotNum5Grammar) 2 2 [2] [3] _ hrule hsub

private def buildNum5Stage1 (m : ℕ) :
    ∀ k : ℕ,
      Spine quotNum5Grammar 1
        (List.replicate k (1 : Fin 5) ++ List.replicate m 2 ++
          List.replicate m 3 ++ [4] ++ List.replicate k 1)
  | 0 => by
      have h2 := buildNum5Stage2 m
      have hrule :
          (⟨[], 1, [],
            ([] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 2] ++
              ([4] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) (Fin 3)) ∈
            quotNum5Grammar.rules := by
        simp [quotNum5Grammar]
      simpa [List.append_assoc] using
        (Spine.cons (g := quotNum5Grammar) 1 2 [] [4] _ hrule h2)
  | k + 1 => by
      have hsub := buildNum5Stage1 m k
      have hrule :
          (⟨[], 1, [],
            ([1] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 1] ++
              ([1] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) (Fin 3)) ∈
            quotNum5Grammar.rules := by
        simp [quotNum5Grammar]
      have hword :
          ([1] : List (Fin 5)) ++
              (List.replicate k 1 ++ List.replicate m 2 ++
                List.replicate m 3 ++ [4] ++ List.replicate k 1) ++ [1] =
            List.replicate (k + 1) 1 ++ List.replicate m 2 ++
              List.replicate m 3 ++ [4] ++ List.replicate (k + 1) 1 := by
        have hw :=
          wrap_replicate_both (1 : Fin 5) (List.replicate m 2 ++ List.replicate m 3 ++ [4]) k
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      exact hword ▸ Spine.cons (g := quotNum5Grammar) 1 1 [1] [1] _ hrule hsub

private def buildNum5Stage0 (k m : ℕ) :
    ∀ n : ℕ,
      Spine quotNum5Grammar 0
        (List.replicate n (0 : Fin 5) ++ List.replicate k 1 ++ List.replicate m 2 ++
          List.replicate m 3 ++ [4] ++ List.replicate k 1 ++ List.replicate n 0)
  | 0 => by
      have h1 := buildNum5Stage1 m k
      have hrule :
          (⟨[], 0, [],
            ([] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 1] ++
              ([] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) (Fin 3)) ∈
            quotNum5Grammar.rules := by
        simp [quotNum5Grammar]
      simpa [List.append_assoc] using
        (Spine.cons (g := quotNum5Grammar) 0 1 [] [] _ hrule h1)
  | n + 1 => by
      have hsub := buildNum5Stage0 k m n
      have hrule :
          (⟨[], 0, [],
            ([0] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 0] ++
              ([0] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) (Fin 3)) ∈
            quotNum5Grammar.rules := by
        simp [quotNum5Grammar]
      have hword :
          ([0] : List (Fin 5)) ++
              (List.replicate n 0 ++ List.replicate k 1 ++ List.replicate m 2 ++
                List.replicate m 3 ++ [4] ++ List.replicate k 1 ++ List.replicate n 0) ++ [0] =
            List.replicate (n + 1) 0 ++ List.replicate k 1 ++ List.replicate m 2 ++
              List.replicate m 3 ++ [4] ++ List.replicate k 1 ++ List.replicate (n + 1) 0 := by
        have hw := wrap_replicate_both (0 : Fin 5)
          (List.replicate k 1 ++ List.replicate m 2 ++ List.replicate m 3 ++
            [4] ++ List.replicate k 1) n
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      exact hword ▸ Spine.cons (g := quotNum5Grammar) 0 0 [0] [0] _ hrule hsub

private def Num5Semantics : Fin 3 → List (Fin 5) → Prop
  | 2, w => ∃ m : ℕ, w = List.replicate m 2 ++ List.replicate m 3
  | 1, w => ∃ k m : ℕ,
      w = List.replicate k 1 ++ List.replicate m 2 ++ List.replicate m 3 ++
            [4] ++ List.replicate k 1
  | 0, w => w ∈ quotNum5

private lemma spine_num5_sound :
    ∀ {B : Fin 3} {w : List (Fin 5)},
      Spine quotNum5Grammar B w → Num5Semantics B w
  | B, _, Spine.last _ m₀ hr => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 5) (N := Fin 3)) :=
        fun _ _ hab => by injection hab
      simp only [quotNum5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal 0 : symbol (Fin 5) (Fin 3)) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal 1 : symbol (Fin 5) (Fin 3)) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal 1 : symbol (Fin 5) (Fin 3)) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal 2 : symbol (Fin 5) (Fin 3)) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal 2 : symbol (Fin 5) (Fin 3)) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ hB _ hout
        subst hB
        have hm₀ : m₀ = [] := hinj.list_map hout
        subst hm₀
        exact ⟨0, rfl⟩
  | B, _, Spine.cons _ C u v m₀ hr rest => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 5) (N := Fin 3)) :=
        fun _ _ hab => by injection hab
      have ih := spine_num5_sound rest
      simp only [quotNum5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([0] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 0] ++
              ([0] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotNum5Grammar) hout'
        subst hC
        have hu' : u = [0] := hinj.list_map hu
        have hv' : v = [0] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨n, k, m, rfl⟩ := ih
        refine ⟨n + 1, k, m, ?_⟩
        have hw := wrap_replicate_both (0 : Fin 5)
          (List.replicate k 1 ++ List.replicate m 2 ++ List.replicate m 3 ++
            [4] ++ List.replicate k 1) n
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 1] ++
              ([] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotNum5Grammar) hout'
        subst hC
        have hu' : u = [] := hinj.list_map hu
        have hv' : v = [] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨k, m, rfl⟩ := ih
        exact ⟨0, k, m, by simp [List.append_assoc]⟩
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([1] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 1] ++
              ([1] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotNum5Grammar) hout'
        subst hC
        have hu' : u = [1] := hinj.list_map hu
        have hv' : v = [1] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨k, m, rfl⟩ := ih
        refine ⟨k + 1, m, ?_⟩
        have hw :=
          wrap_replicate_both (1 : Fin 5) (List.replicate m 2 ++ List.replicate m 3 ++ [4]) k
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 2] ++
              ([4] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotNum5Grammar) hout'
        subst hC
        have hu' : u = [] := hinj.list_map hu
        have hv' : v = [4] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨m, rfl⟩ := ih
        exact ⟨0, m, by simp [List.append_assoc]⟩
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([2] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal 2] ++
              ([3] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotNum5Grammar) hout'
        subst hC
        have hu' : u = [2] := hinj.list_map hu
        have hv' : v = [3] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨m, rfl⟩ := ih
        refine ⟨m + 1, ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal C : symbol (Fin 5) (Fin 3)) ∈
            ([] : List (symbol (Fin 5) (Fin 3))) := by
          rw [← hout]; simp
        cases hmem

private lemma quotNum5_is_Linear : is_Linear quotNum5 := by
  refine ⟨quotNum5Grammar, quotNum5Grammar_linear, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨sp⟩ := exists_spine quotNum5Grammar_linear hw
    exact spine_num5_sound sp
  · rintro ⟨n, k, m, rfl⟩
    exact (buildNum5Stage0 k m n).derives

@[reducible]
private def quotDen5Grammar : grammar (Fin 5) where
  nt := Bool
  initial := false
  rules := [
    ⟨[], false, [], [symbol.terminal 4, symbol.nonterminal true]⟩,
    ⟨[], true, [], [symbol.terminal 1, symbol.nonterminal true, symbol.terminal 0]⟩,
    ⟨[], true, [], []⟩
  ]

private lemma quotDen5Grammar_linear : grammar_linear quotDen5Grammar := by
  intro r hr
  simp only [quotDen5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨rfl, rfl, Or.inr ⟨[4], true, [], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨[1], true, [0], rfl⟩⟩
  · exact ⟨rfl, rfl, Or.inl (fun _ hx => nomatch hx)⟩

private def buildDen5True :
    ∀ r : ℕ, Spine quotDen5Grammar true (List.replicate r (1 : Fin 5) ++ List.replicate r 0)
  | 0 => Spine.last (g := quotDen5Grammar) true [] (by simp [quotDen5Grammar])
  | r + 1 => by
      have hsub := buildDen5True r
      have hrule :
          (⟨[], true, [],
            ([1] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([0] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) Bool) ∈
            quotDen5Grammar.rules := by
        simp [quotDen5Grammar]
      have hword :
          ([1] : List (Fin 5)) ++ (List.replicate r 1 ++ List.replicate r 0) ++ [0] =
            List.replicate (r + 1) 1 ++ List.replicate (r + 1) 0 := by
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      exact hword ▸ Spine.cons (g := quotDen5Grammar) true true [1] [0] _ hrule hsub

private def Den5Semantics : Bool → List (Fin 5) → Prop
  | true, w => ∃ r : ℕ, w = List.replicate r 1 ++ List.replicate r 0
  | false, w => w ∈ quotDen5

private lemma spine_den5_sound :
    ∀ {B : Bool} {w : List (Fin 5)},
      Spine quotDen5Grammar B w → Den5Semantics B w
  | B, _, Spine.last _ m₀ hr => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 5) (N := Bool)) :=
        fun _ _ hab => by injection hab
      simp only [quotDen5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal true : symbol (Fin 5) Bool) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal true : symbol (Fin 5) Bool) ∈ m₀.map symbol.terminal := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · injection h with _ hB _ hout
        subst hB
        have hm₀ : m₀ = [] := hinj.list_map hout
        subst hm₀
        exact ⟨0, rfl⟩
  | B, _, Spine.cons _ C u v m₀ hr rest => by
      have hinj : Function.Injective (symbol.terminal (T := Fin 5) (N := Bool)) :=
        fun _ _ hab => by injection hab
      have ih := spine_den5_sound rest
      simp only [quotDen5Grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([4] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotDen5Grammar) hout'
        subst hC
        have hu' : u = [4] := hinj.list_map hu
        have hv' : v = [] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨r, rfl⟩ := ih
        exact ⟨r, by simp⟩
      · injection h with _ hB _ hout
        subst hB
        have hout' :
            ([1] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal true] ++
              ([0] : List (Fin 5)).map symbol.terminal =
            u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal := by
          simpa using hout.symm
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := quotDen5Grammar) hout'
        subst hC
        have hu' : u = [1] := hinj.list_map hu
        have hv' : v = [0] := hinj.list_map hv
        subst hu' hv'
        obtain ⟨r, rfl⟩ := ih
        refine ⟨r + 1, ?_⟩
        rw [List.replicate_succ, List.replicate_succ']
        simp [List.append_assoc]
      · injection h with _ _ _ hout
        have hmem : (symbol.nonterminal C : symbol (Fin 5) Bool) ∈
            ([] : List (symbol (Fin 5) Bool)) := by
          rw [← hout]; simp
        cases hmem

private lemma quotDen5_is_Linear : is_Linear quotDen5 := by
  refine ⟨quotDen5Grammar, quotDen5Grammar_linear, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨sp⟩ := exists_spine quotDen5Grammar_linear hw
    exact spine_den5_sound sp
  · rintro ⟨r, rfl⟩
    have htrue := buildDen5True r
    have hrule :
        (⟨[], false, [],
          ([4] : List (Fin 5)).map symbol.terminal ++ [symbol.nonterminal true] ++
            ([] : List (Fin 5)).map symbol.terminal⟩ : grule (Fin 5) Bool) ∈
          quotDen5Grammar.rules := by
      simp [quotDen5Grammar]
    have hsp : Spine quotDen5Grammar false ([4] ++ List.replicate r 1 ++ List.replicate r 0) := by
      simpa using Spine.cons (g := quotDen5Grammar) false true [4] [] _ hrule htrue
    exact hsp.derives

private lemma split_at_first_nonmem {α : Type} {c : α} :
    ∀ {u₁ u₂ v₁ v₂ : List α},
      c ∉ u₁ → c ∉ u₂ →
      u₁ ++ (c :: v₁) = u₂ ++ (c :: v₂) →
      u₁ = u₂ ∧ v₁ = v₂
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: _, _, _, _, hu₂, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (fun hy => hu₂ (by simp [hy]))
  | x :: _, [], _, _, hu₁, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (fun hx => hu₁ (by simp [hx]))
  | x :: u₁, y :: u₂, _, _, hu₁, hu₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hu, hv⟩ := split_at_first_nonmem
        (fun hm => hu₁ (List.mem_cons_of_mem _ hm))
        (fun hm => hu₂ (List.mem_cons_of_mem _ hm)) h'
      exact ⟨congrArg (x :: ·) hu, hv⟩

private lemma split_at_last_nonmem {α : Type} {c : α} {p₁ p₂ s₁ s₂ : List α}
    (hs₁ : c ∉ s₁) (hs₂ : c ∉ s₂)
    (h : p₁ ++ (c :: s₁) = p₂ ++ (c :: s₂)) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  have hrev : s₁.reverse ++ (c :: p₁.reverse) = s₂.reverse ++ (c :: p₂.reverse) := by
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.append_assoc] using this
  obtain ⟨hs_rev, hp_rev⟩ := split_at_first_nonmem
    (by simpa using hs₁) (by simpa using hs₂) hrev
  exact ⟨by simpa using congrArg List.reverse hp_rev,
    by simpa using congrArg List.reverse hs_rev⟩

private lemma mem_map_castSucc_anbncmdm_iff (w : List (Fin 5)) :
    w ∈ Language.map Fin.castSucc anbncmdm ↔
      ∃ n m : ℕ,
        w = List.replicate n 0 ++ List.replicate n 1 ++
              List.replicate m 2 ++ List.replicate m 3 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Language.mem_mul.mp hu
    obtain ⟨n, hsn⟩ := eq_of_mem_map_anbn hs
    obtain ⟨m, htm⟩ := eq_of_mem_map_anbn ht
    refine ⟨n, m, ?_⟩
    rw [hsn, htm]
    simp only [f4, g4, Bool.false_eq_true, if_false, if_true, List.map_append,
      List.map_replicate, List.append_assoc]
    rfl
  · rintro ⟨n, m, rfl⟩
    refine ⟨(List.replicate n (0 : Fin 4) ++ List.replicate n 1) ++
      (List.replicate m 2 ++ List.replicate m 3), ?_, ?_⟩
    · exact Language.append_mem_mul (by simpa [f4] using mem_map_anbn f4 n)
        (by simpa [g4] using mem_map_anbn g4 m)
    · simp only [List.map_append, List.map_replicate, List.append_assoc]
      rfl

private lemma quotNum5_div_quotDen5 :
    quotNum5 / quotDen5 = Language.map Fin.castSucc anbncmdm := by
  ext w
  rw [mem_map_castSucc_anbncmdm_iff]
  constructor
  · rintro ⟨s, ⟨r, rfl⟩, ⟨n, k, m, hws⟩⟩
    have h4_not_r : (4 : Fin 5) ∉ List.replicate r (1 : Fin 5) ++ List.replicate r 0 := by
      simp [List.mem_append, List.mem_replicate]
    have h4_not_kn : (4 : Fin 5) ∉ List.replicate k (1 : Fin 5) ++ List.replicate n 0 := by
      simp [List.mem_append, List.mem_replicate]
    have hws' :
        w ++ ((4 : Fin 5) :: (List.replicate r 1 ++ List.replicate r 0)) =
          (List.replicate n 0 ++ List.replicate k 1 ++ List.replicate m 2 ++
            List.replicate m 3) ++
            ((4 : Fin 5) :: (List.replicate k 1 ++ List.replicate n 0)) := by
      simpa [List.append_assoc] using hws
    obtain ⟨rfl, htail⟩ := split_at_last_nonmem h4_not_r h4_not_kn hws'
    have hc1 := congrArg (List.count (1 : Fin 5)) htail
    have hc0 := congrArg (List.count (0 : Fin 5)) htail
    simp only [List.count_append, List.count_replicate] at hc1 hc0
    have hkn : k = n := by
      have h10 : ((1 : Fin 5) == 0) = false := by decide
      have h01 : ((0 : Fin 5) == 1) = false := by decide
      simp [h10, h01] at hc1 hc0
      omega
    subst hkn
    exact ⟨k, m, rfl⟩
  · rintro ⟨n, m, rfl⟩
    refine ⟨[4] ++ List.replicate n 1 ++ List.replicate n 0, ⟨n, rfl⟩, n, n, m, ?_⟩
    simp [List.append_assoc]

/-! ## Step 2: Encoding into `Bool` via self-synchronizing prefix code -/

private def code5 (i : Fin 5) : List Bool :=
  List.replicate (i.val + 1) true ++ [false]

private lemma eq_of_replicate_true_append_false :
    ∀ {a b : ℕ} {s t : List Bool},
      List.replicate a true ++ (false :: s) = List.replicate b true ++ (false :: t) →
      a = b ∧ s = t
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, _, _, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hab, hst⟩ := eq_of_replicate_true_append_false h
      exact ⟨congrArg Nat.succ hab, hst⟩

private lemma code5_prefix_inj {i j : Fin 5} {u v : List Bool}
    (h : code5 i ++ u = code5 j ++ v) : i = j ∧ u = v := by
  have h' :
      List.replicate (i.val + 1) true ++ (false :: u) =
        List.replicate (j.val + 1) true ++ (false :: v) := by
    simpa [code5, List.append_assoc] using h
  obtain ⟨hij, huv⟩ := eq_of_replicate_true_append_false h'
  exact ⟨Fin.ext (by omega), huv⟩

private lemma code5_flatMap_injective :
    ∀ {w₁ w₂ : List (Fin 5)}, w₁.flatMap code5 = w₂.flatMap code5 → w₁ = w₂
  | [], [], _ => rfl
  | [], j :: _, h => by
      have hlen := congrArg List.length h
      simp [code5] at hlen
  | i :: _, [], h => by
      have hlen := congrArg List.length h
      simp [code5] at hlen
  | i :: w₁, j :: w₂, h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨rfl, h'⟩ := code5_prefix_inj h
      exact congrArg (i :: ·) (code5_flatMap_injective h')

private lemma split_replicate_true_prefix :
    ∀ (p : List Bool) {q r : List Bool} {n : ℕ},
      p.length ≤ n →
      p ++ q = List.replicate n true ++ r →
      q = List.replicate (n - p.length) true ++ r
  | [], _, _, _, _, h => by simpa using h
  | _ :: _, _, _, 0, hlen, _ => by simp at hlen
  | _ :: p, _, _, n + 1, hlen, h => by
      simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at h
      simpa [Nat.succ_sub_succ_eq_sub] using
        split_replicate_true_prefix p (Nat.le_of_succ_le_succ (by simpa using hlen)) h.2

private lemma code5_align_at_four :
    ∀ (z : List (Fin 5)) {w_bool s' : List Bool},
      w_bool ++ (code5 4 ++ s') = z.flatMap code5 →
      ∃ w₀ : List (Fin 5), w_bool = w₀.flatMap code5
  | [], w_bool, s', h => by
      have hlen := congrArg List.length h
      simp [code5] at hlen
  | b :: z', w_bool, s', h => by
      simp only [List.flatMap_cons] at h
      cases w_bool with
      | nil => exact ⟨[], rfl⟩
      | cons wb w_tl =>
          by_cases hlt : (wb :: w_tl).length < (code5 b).length
          · exfalso
            have hlen_b : (code5 b).length = b.val + 2 := by simp [code5]
            have hw_le : (wb :: w_tl).length ≤ b.val + 1 := by omega
            have hw_pos : 0 < (wb :: w_tl).length := by simp
            have h' :
                (wb :: w_tl) ++ (code5 4 ++ s') =
                  List.replicate (b.val + 1) true ++ (false :: z'.flatMap code5) := by
              simpa [code5, List.append_assoc] using h
            have hq := split_replicate_true_prefix (wb :: w_tl) hw_le h'
            have hq' :
                List.replicate 5 true ++ (false :: s') =
                  List.replicate ((b.val + 1) - (wb :: w_tl).length) true ++
                    (false :: z'.flatMap code5) := by
              simpa [code5, List.append_assoc] using hq
            obtain ⟨h5, _⟩ := eq_of_replicate_true_append_false hq'
            have hb_lt := b.isLt
            omega
          · push Not at hlt
            obtain ⟨w_rest, hw_eq, hrest⟩ :
                ∃ w_rest, wb :: w_tl = code5 b ++ w_rest ∧
                  w_rest ++ (code5 4 ++ s') = z'.flatMap code5 := by
              rcases List.append_eq_append_iff.mp h with ⟨c, hcb, hc⟩ | ⟨c, hw_eq, hc⟩
              · have hclen := congrArg List.length hcb
                simp only [List.length_append] at hclen
                have hc_nil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hc_nil
                exact ⟨[], by simpa using hcb.symm, by simpa using hc⟩
              · exact ⟨c, hw_eq, hc.symm⟩
            obtain ⟨w₀, hrest_eq⟩ := code5_align_at_four z' hrest
            exact ⟨b :: w₀, by rw [hw_eq, hrest_eq, List.flatMap_cons]⟩

private def quotNumBool : Language Bool := quotNum5.homomorphicImage code5
private def quotDenBool : Language Bool := quotDen5.homomorphicImage code5

private lemma quotNumBool_is_Linear : is_Linear quotNumBool :=
  is_Linear_homomorphicImage quotNum5 code5 quotNum5_is_Linear

private lemma quotDenBool_is_Linear : is_Linear quotDenBool :=
  is_Linear_homomorphicImage quotDen5 code5 quotDen5_is_Linear

private lemma quotBool_eq_homomorphicImage :
    quotNumBool / quotDenBool =
      (Language.map Fin.castSucc anbncmdm).homomorphicImage code5 := by
  rw [← quotNum5_div_quotDen5]
  ext w_bool
  rw [mem_homomorphicImage_iff]
  constructor
  · rintro ⟨s_bool, hs_bool, hws_bool⟩
    rw [quotDenBool, mem_homomorphicImage_iff] at hs_bool
    rw [quotNumBool, mem_homomorphicImage_iff] at hws_bool
    obtain ⟨s, ⟨r, rfl⟩, rfl⟩ := hs_bool
    obtain ⟨z, hz, hz_eq⟩ := hws_bool
    have halign :
        w_bool ++
            (code5 4 ++ (List.replicate r (1 : Fin 5) ++ List.replicate r 0).flatMap code5) =
          z.flatMap code5 := by
      simpa [List.flatMap_append, List.append_assoc] using hz_eq
    obtain ⟨w₀, rfl⟩ := code5_align_at_four z halign
    have hw₀s : (w₀ ++ ([4] ++ List.replicate r 1 ++ List.replicate r 0)).flatMap code5 =
        z.flatMap code5 := by
      simpa [List.flatMap_append] using hz_eq
    have heq_z := code5_flatMap_injective hw₀s
    subst heq_z
    exact ⟨w₀, ⟨[4] ++ List.replicate r 1 ++ List.replicate r 0, ⟨r, rfl⟩, hz⟩, rfl⟩
  · rintro ⟨w₀, ⟨s, hs, hw₀s⟩, rfl⟩
    refine ⟨s.flatMap code5, ?_, ?_⟩
    · rw [quotDenBool, mem_homomorphicImage_iff]
      exact ⟨s, hs, rfl⟩
    · rw [quotNumBool, mem_homomorphicImage_iff]
      exact ⟨w₀ ++ s, hw₀s, (List.flatMap_append ..).symm⟩

private def code4 : Fin 4 → List Bool := code5 ∘ Fin.castSucc

private lemma flatMap_code4_eq_map_castSucc :
    ∀ u : List (Fin 4), u.flatMap code4 = (u.map Fin.castSucc).flatMap code5
  | [] => rfl
  | a :: u => by
      rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, flatMap_code4_eq_map_castSucc u]
      rfl

private lemma invHom_quotBool_eq_anbncmdm :
    (quotNumBool / quotDenBool).inverseHomomorphicImage code4 = anbncmdm := by
  rw [quotBool_eq_homomorphicImage]
  ext u
  change (u.map code4).flatten ∈ (Language.map Fin.castSucc anbncmdm).homomorphicImage code5 ↔
    u ∈ anbncmdm
  rw [← List.flatMap_def, mem_homomorphicImage_iff, flatMap_code4_eq_map_castSucc]
  constructor
  · rintro ⟨v, ⟨u', hu', rfl⟩, heq⟩
    have hu_eq : u.map Fin.castSucc = u'.map Fin.castSucc := code5_flatMap_injective heq
    have : u = u' := (List.map_injective_iff.mpr (Fin.castSucc_injective 4)) hu_eq
    rwa [this]
  · intro hu
    exact ⟨u.map Fin.castSucc, ⟨u, hu, rfl⟩, rfl⟩

private lemma quotBool_not_is_Linear : ¬ is_Linear (quotNumBool / quotDenBool) := by
  intro hLin
  have hInv := is_Linear_inverseHomomorphicImage (quotNumBool / quotDenBool) code4 hLin
  rw [invHom_quotBool_eq_anbncmdm] at hInv
  exact anbncmdm_not_is_Linear hInv

private lemma map_rightQuotient_injective {α β : Type} {f : α → β}
    (hf : Function.Injective f) (L R : Language α) :
    Language.map f (Language.rightQuotient L R) =
      Language.rightQuotient (Language.map f L) (Language.map f R) := by
  ext w
  constructor
  · rintro ⟨u, ⟨v, hvR, huvL⟩, rfl⟩
    exact ⟨v.map f, ⟨v, hvR, rfl⟩, ⟨u ++ v, huvL, by simp⟩⟩
  · rintro ⟨v, ⟨v₀, hv₀R, hv_eq⟩, ⟨z, hzL, hz⟩⟩
    rw [← hv_eq] at hz
    obtain ⟨w₀, v₁, hz_eq, hw₀, hv₁⟩ := List.map_eq_append_iff.mp hz
    have hv₁_eq : v₁ = v₀ := (List.map_injective_iff.mpr hf) hv₁
    rw [hv₁_eq] at hz_eq
    rw [← hw₀]
    have hzL' : w₀ ++ v₀ ∈ L := by
      change (w₀ ++ v₀) ∈ (show Set (List α) from L)
      change z ∈ (show Set (List α) from L) at hzL
      simpa [hz_eq] using hzL
    exact ⟨w₀, ⟨v₀, hv₀R, hzL'⟩, rfl⟩

/-- Over any alphabet with at least 2 elements, there exist two linear languages whose right
quotient is not linear. -/
public theorem exists_Linear_rightQuotient_not_Linear (e : Bool ↪ T) :
    ∃ L₁ L₂ : Language T, is_Linear L₁ ∧ is_Linear L₂ ∧ ¬ is_Linear (L₁ / L₂) := by
  refine ⟨Language.map e quotNumBool, Language.map e quotDenBool,
    is_Linear_map quotNumBool_is_Linear e, is_Linear_map quotDenBool_is_Linear e, ?_⟩
  intro hq
  change is_Linear (Language.rightQuotient _ _) at hq
  rw [← map_rightQuotient_injective e.injective] at hq
  exact quotBool_not_is_Linear (is_Linear_of_map_injective e.injective hq)

/-- Linear languages are **not** closed under right quotient over any alphabet with at least
2 elements. -/
public theorem Linear_not_closedUnderRightQuotient (e : Bool ↪ T) :
    ¬ ClosedUnderRightQuotient (@is_Linear T) := by
  intro hclosed
  obtain ⟨L₁, L₂, h₁, h₂, hnot⟩ := exists_Linear_rightQuotient_not_Linear e
  exact hnot (hclosed L₁ L₂ h₁ h₂)

/-- Linear languages are not closed under right quotient over any finite alphabet with at least
2 elements. -/
public theorem Linear_not_closedUnderRightQuotient_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) : ¬ ClosedUnderRightQuotient (@is_Linear T) := by
  let πB : Bool ≃ Fin (Fintype.card Bool) := Fintype.equivFin Bool
  let πT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hBT : Fintype.card Bool ≤ Fintype.card T := by simpa using hT
  exact Linear_not_closedUnderRightQuotient
    (πB.toEmbedding.trans ((Fin.castLEEmb hBT).trans πT.symm.toEmbedding))

end
