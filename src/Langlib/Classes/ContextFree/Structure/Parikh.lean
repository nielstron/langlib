module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Structure.Semilinear
public import Langlib.Classes.ContextFree.Definition
public import Langlib.Classes.Regular.Definition
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import Langlib.Classes.ContextFree.Structure.Parikh.Goldstine
import Langlib.Grammars.ContextFree.MathlibCFG
import Langlib.Classes.ContextFree.NormalForms.ChomskyNormalFormTranslation
import Langlib.Automata.FiniteState.Equivalence.Regular
import Langlib.Classes.Regular.Inclusion.ContextFree
import Langlib.Classes.Regular.Closure.Union
import Langlib.Classes.Regular.Closure.Concatenation
import Langlib.Classes.Regular.Closure.Star
import Langlib.Classes.Regular.Examples.TopBot
import Langlib.Classes.Regular.Examples.SingletonWord
@[expose]
public section

/-! # Parikh's Theorem and the Semilinear Characterization

This file proves **Parikh's Theorem** (1966): over a finite alphabet, every context-free language is
commutatively equivalent (`Language.ParikhEquiv`) to a regular language, and the subsets of `T → ℕ`
arising as Parikh images of context-free languages, regular languages, and semilinear sets all
coincide.

## Main declarations

- `wordOfParikh` — canonical word realizing a given Parikh vector `v : T → ℕ` over `[Fintype T]`.
- `parikhVector_wordOfParikh` — `parikhVector (wordOfParikh v) = v`.
- `isSemilinearSet_parikhImage_of_is_CF` — the Parikh image of any context-free language is
  semilinear (holds over any `[DecidableEq T]`, without requiring `[Fintype T]`).
- `exists_RG_parikhEquiv_of_isSemilinearSet` — every semilinear set over a finite alphabet is the
  Parikh image of a regular language.
- `parikh_theorem` — every context-free language over a finite alphabet has a Parikh-equivalent
  regular language.
- `isSemilinearSet_iff_exists_CF`, `isSemilinearSet_iff_exists_RG`,
  `exists_CF_parikhImage_iff_exists_RG` — 3-way equivalence between semilinear sets, Parikh images
  of CFLs, and Parikh images of regular languages.
-/

open scoped Pointwise

section SemilinearToRegular

variable {T : Type*}

private theorem count_flatMap_replicate [DecidableEq T] :
    ∀ (l : List T), l.Nodup → ∀ (v : T → ℕ) (b : T),
      (l.flatMap fun a => List.replicate (v a) a).count b = if b ∈ l then v b else 0
  | [], _, _, _ => by simp
  | a :: as, hnodup, v, b => by
    rcases List.nodup_cons.mp hnodup with ⟨ha_not_mem, has_nodup⟩
    simp only [List.flatMap_cons, List.count_append,
      count_flatMap_replicate as has_nodup v b, List.mem_cons]
    by_cases hba : b = a
    · subst hba
      simp [ha_not_mem]
    · have hab : a ≠ b := Ne.symm hba
      simp [hba, List.count_replicate, hab]

/-- Canonical word realizing a Parikh vector `v : T → ℕ` over a finite alphabet `T`, obtained by
repeating each symbol `a` in `(Finset.univ : Finset T).toList` `v a` times. -/
public noncomputable def wordOfParikh [Fintype T] (v : T → ℕ) : List T :=
  (Finset.univ : Finset T).toList.flatMap fun a => List.replicate (v a) a

@[simp]
public theorem parikhVector_wordOfParikh [Fintype T] [DecidableEq T] (v : T → ℕ) :
    parikhVector (wordOfParikh v) = v := by
  ext b
  simp only [parikhVector_apply, wordOfParikh]
  rw [count_flatMap_replicate (Finset.univ : Finset T).toList (Finset.nodup_toList _) v b]
  have hmem : b ∈ (Finset.univ : Finset T).toList := Finset.mem_toList.mpr (Finset.mem_univ b)
  simp [hmem]

private noncomputable def langOfPeriods [Fintype T] : List (T → ℕ) → Language T
  | [] => ⊥
  | p :: ps => ({wordOfParikh p} : Language T) + langOfPeriods ps

private theorem isRegular_langOfPeriods {α : Type} [Fintype α] :
    ∀ (ps : List (α → ℕ)), (langOfPeriods ps).IsRegular
  | [] => Language.isRegular_bot
  | p :: ps =>
    Language.IsRegular.add' (singletonWordLanguage_isRegular (wordOfParikh p))
      (isRegular_langOfPeriods ps)

private theorem parikhImage_langOfPeriods [Fintype T] [DecidableEq T] :
    ∀ (ps : List (T → ℕ)), (langOfPeriods ps).parikhImage = { p | p ∈ ps }
  | [] => by
    ext v
    simp [langOfPeriods]
  | p :: ps => by
    rw [langOfPeriods, Language.parikhImage_add, Language.parikhImage_singleton,
      parikhVector_wordOfParikh, parikhImage_langOfPeriods ps]
    ext v
    simp

public theorem exists_isRegular_parikhImage_of_isLinearSet {T : Type} [Fintype T] [DecidableEq T]
    {S : Set (T → ℕ)} (hS : IsLinearSet S) :
    ∃ R : Language T, R.IsRegular ∧ R.parikhImage = S := by
  rcases (isLinearSet_iff_exists_image_closure S).mp hS with ⟨b, P, rfl⟩
  let R : Language T := ({wordOfParikh b} : Language T) * KStar.kstar (langOfPeriods P.toList)
  have hR_reg : R.IsRegular :=
    Language.IsRegular.mul' (singletonWordLanguage_isRegular (wordOfParikh b))
      (Language.IsRegular.kstar' (isRegular_langOfPeriods P.toList))
  refine ⟨R, hR_reg, ?_⟩
  dsimp only [R]
  rw [Language.parikhImage_mul, Language.parikhImage_singleton, parikhVector_wordOfParikh,
    Language.parikhImage_kstar, parikhImage_langOfPeriods]
  have hP : { p : T → ℕ | p ∈ P.toList } = (P : Set (T → ℕ)) := by
    ext p
    simp
  rw [hP, Set.singleton_add]

public theorem exists_isRegular_parikhImage_of_isSemilinearSet {T : Type} [Fintype T]
    [DecidableEq T] {S : Set (T → ℕ)} (hS : IsSemilinearSet S) :
    ∃ R : Language T, R.IsRegular ∧ R.parikhImage = S := by
  rcases (isSemilinearSet_iff_exists_list S).mp hS with ⟨components, hcomp, rfl⟩
  clear hS
  induction components with
  | nil =>
    refine ⟨⊥, Language.isRegular_bot, ?_⟩
    simp
  | cons A cs ih =>
    rcases exists_isRegular_parikhImage_of_isLinearSet (hcomp A List.mem_cons_self) with
      ⟨R₁, hR₁, hEq₁⟩
    rcases ih (fun B hB => hcomp B (List.mem_cons_of_mem A hB)) with ⟨R₂, hR₂, hEq₂⟩
    refine ⟨R₁ + R₂, Language.IsRegular.add' hR₁ hR₂, ?_⟩
    rw [Language.parikhImage_add, hEq₁, hEq₂]
    simp

/-- Every semilinear subset of `T → ℕ` over a finite alphabet `T` is the Parikh image of a regular
language (`is_RG`). -/
public theorem exists_RG_parikhEquiv_of_isSemilinearSet {T : Type} [Fintype T] [DecidableEq T]
    {S : Set (T → ℕ)} (hS : IsSemilinearSet S) :
    ∃ R : Language T, is_RG R ∧ R.parikhImage = S := by
  rcases exists_isRegular_parikhImage_of_isSemilinearSet hS with ⟨R, hR, hEq⟩
  exact ⟨R, is_RG_of_isRegular hR, hEq⟩

end SemilinearToRegular

section ContextFreeToSemilinear

/-- The Parikh image of any Mathlib context-free language is semilinear (without requiring a finite
terminal alphabet). -/
public theorem Language.IsContextFree.isSemilinearSet_parikhImage {T : Type} [DecidableEq T]
    {L : Language T} (hL : L.IsContextFree) :
    IsSemilinearSet L.parikhImage := by
  classical
  rcases hL with ⟨g, rfl⟩
  have hCNF : IsSemilinearSet (g.language \ {[]}).parikhImage := by
    rw [g.toCNF_correct]
    exact g.toCNF.isSemilinearSet_parikhImage
  by_cases hε : ([] : List T) ∈ g.language
  · have hsplit : g.language = (g.language \ {[]}) + ({[]} : Language T) := by
      ext w
      change w ∈ g.language ↔ (w ∈ g.language ∧ w ≠ []) ∨ w = []
      by_cases hw : w = []
      · subst hw; simp [hε]
      · simp [hw]
    rw [hsplit, Language.parikhImage_add, Language.parikhImage_singleton, parikhVector_nil]
    exact IsSemilinearSet.union hCNF (IsSemilinearSet.singleton 0)
  · have hdiff : g.language = g.language \ {[]} := by
      ext w
      change w ∈ g.language ↔ w ∈ g.language ∧ w ≠ []
      exact ⟨fun hw => ⟨hw, fun h => hε (h ▸ hw)⟩, And.left⟩
    rw [hdiff]
    exact hCNF

/-- The Parikh image of any context-free language (`is_CF`) is semilinear. Note that `[Fintype T]`
is not needed because every CFG uses only finitely many rules. -/
public theorem isSemilinearSet_parikhImage_of_is_CF {T : Type} [DecidableEq T]
    {L : Language T} (hL : is_CF L) :
    IsSemilinearSet L.parikhImage :=
  (is_CF_iff_isContextFree.mp hL).isSemilinearSet_parikhImage

/-- The Parikh image of any regular language (`is_RG`) is semilinear. -/
public theorem isSemilinearSet_parikhImage_of_is_RG {T : Type} [DecidableEq T]
    {R : Language T} (hR : is_RG R) :
    IsSemilinearSet R.parikhImage :=
  isSemilinearSet_parikhImage_of_is_CF (is_CF_of_is_RG hR)

end ContextFreeToSemilinear

section HeadlineTheorems

variable {T : Type} [Fintype T] [DecidableEq T]

/-- **Parikh's Theorem**: Every context-free language over a finite alphabet is Parikh-equivalent
(commutatively equivalent) to a regular language. -/
public theorem parikh_theorem (L : Language T) (hL : is_CF L) :
    ∃ R : Language T, is_RG R ∧ L.ParikhEquiv R := by
  rcases exists_RG_parikhEquiv_of_isSemilinearSet (isSemilinearSet_parikhImage_of_is_CF hL) with
    ⟨R, hR, hEq⟩
  exact ⟨R, hR, hEq.symm⟩

/-- Mathlib-facing formulation of Parikh's Theorem (`Language.IsContextFree` to
`Language.IsRegular`). -/
public theorem Language.IsContextFree.exists_isRegular_parikhEquiv {L : Language T}
    (hL : L.IsContextFree) :
    ∃ R : Language T, R.IsRegular ∧ L.ParikhEquiv R := by
  rcases exists_isRegular_parikhImage_of_isSemilinearSet hL.isSemilinearSet_parikhImage with
    ⟨R, hR, hEq⟩
  exact ⟨R, hR, hEq.symm⟩

/-- Over a finite alphabet, a subset of `T → ℕ` is semilinear if and only if it is the Parikh image
of a context-free language. -/
public theorem isSemilinearSet_iff_exists_CF (S : Set (T → ℕ)) :
    IsSemilinearSet S ↔ ∃ L : Language T, is_CF L ∧ L.parikhImage = S := by
  constructor
  · intro hS
    rcases exists_RG_parikhEquiv_of_isSemilinearSet hS with ⟨R, hR, hEq⟩
    exact ⟨R, is_CF_of_is_RG hR, hEq⟩
  · rintro ⟨L, hL, rfl⟩
    exact isSemilinearSet_parikhImage_of_is_CF hL

/-- Over a finite alphabet, a subset of `T → ℕ` is semilinear if and only if it is the Parikh image
of a regular language. -/
public theorem isSemilinearSet_iff_exists_RG (S : Set (T → ℕ)) :
    IsSemilinearSet S ↔ ∃ R : Language T, is_RG R ∧ R.parikhImage = S := by
  constructor
  · exact exists_RG_parikhEquiv_of_isSemilinearSet
  · rintro ⟨R, hR, rfl⟩
    exact isSemilinearSet_parikhImage_of_is_RG hR

/-- Over a finite alphabet, the Parikh images of context-free languages and regular languages
coincide. -/
public theorem exists_CF_parikhImage_iff_exists_RG (S : Set (T → ℕ)) :
    (∃ L : Language T, is_CF L ∧ L.parikhImage = S) ↔
      (∃ R : Language T, is_RG R ∧ R.parikhImage = S) :=
  (isSemilinearSet_iff_exists_CF S).symm.trans (isSemilinearSet_iff_exists_RG S)

end HeadlineTheorems
