module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Inclusion.QuotientNumeratorNotUltralinear
public import Langlib.Utilities.ClosurePredicates
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # Ultralinear Languages Are Not Closed Under Kleene Star

`quotientLeftBlock` (`{false^(2(n+1)) ++ true^(n+1) | n : ℕ}`) is linear (hence ultralinear),
while its Kleene star `quotientNumerator = KStar.kstar quotientLeftBlock` is not ultralinear
(`not_is_Ultralinear_quotientNumerator`). Transporting along `Bool ↪ T` shows that
`Ultralinear` is not closed under Kleene star over any alphabet of cardinality `≥ 2`.
-/

open Language List

section LeftBlockLinear

@[reducible]
private def quotientLeftBlockGrammar : grammar Bool where
  nt := Unit
  initial := ()
  rules :=
    [⟨[], (), [],
      [symbol.terminal false, symbol.terminal false,
       symbol.nonterminal (), symbol.terminal true]⟩,
     ⟨[], (), [],
      [symbol.terminal false, symbol.terminal false, symbol.terminal true]⟩]

private lemma quotientLeftBlockGrammar_linear :
    grammar_linear quotientLeftBlockGrammar := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨rfl, rfl, Or.inr ⟨[false, false], (), [true], rfl⟩⟩
  · rcases List.mem_singleton.mp hr with rfl
    refine ⟨rfl, rfl, Or.inl ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

private lemma quotientLeftBlock_spine_sound :
    ∀ {u_nt : quotientLeftBlockGrammar.nt} {w : List Bool},
      Spine quotientLeftBlockGrammar u_nt w → w ∈ quotientLeftBlock
  | _, _, .last _ m h => by
      rcases List.mem_cons.mp h with h1 | h2
      · exfalso
        have hout : List.map symbol.terminal m =
            [symbol.terminal false, symbol.terminal false,
             symbol.nonterminal (), symbol.terminal true] :=
          congrArg grule.output_string h1
        have hmem : (symbol.nonterminal () : symbol Bool Unit) ∈ List.map symbol.terminal m := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · rcases List.mem_singleton.mp h2 with h2
        have hout : List.map symbol.terminal m =
            [symbol.terminal false, symbol.terminal false, symbol.terminal true] :=
          congrArg grule.output_string h2
        have hinj : Function.Injective (symbol.terminal (T := Bool) (N := Unit)) :=
          fun _ _ hab => by cases hab; rfl
        have hm : m = [false, false, true] := hinj.list_map hout
        exact ⟨0, hm⟩
  | _, _, .cons _ C u v m h rest => by
      obtain ⟨n, rfl⟩ := quotientLeftBlock_spine_sound rest
      rcases List.mem_cons.mp h with h1 | h2
      · have hout : List.map symbol.terminal u ++ [symbol.nonterminal C] ++
            List.map symbol.terminal v =
            List.map symbol.terminal [false, false] ++ [symbol.nonterminal ()] ++
              List.map symbol.terminal [true] :=
          congrArg grule.output_string h1
        obtain ⟨hu_map, -, hv_map⟩ :=
          eq_of_terminal_sandwich (g := quotientLeftBlockGrammar) hout.symm
        have hinj : Function.Injective (symbol.terminal (T := Bool) (N := Unit)) :=
          fun _ _ hab => by cases hab; rfl
        have hu : u = [false, false] := hinj.list_map hu_map
        have hv : v = [true] := hinj.list_map hv_map
        subst hu hv
        refine ⟨n + 1, ?_⟩
        have hrep_f : [false, false] ++ List.replicate (2 * (n + 1)) false =
            List.replicate (2 * (n + 1 + 1)) false := by
          rw [show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega, List.replicate_add]
          rfl
        have hrep_t : List.replicate (n + 1) true ++ [true] =
            List.replicate (n + 1 + 1) true :=
          List.replicate_succ'.symm
        calc [false, false] ++ (List.replicate (2 * (n + 1)) false ++
                List.replicate (n + 1) true) ++ [true]
            = ([false, false] ++ List.replicate (2 * (n + 1)) false) ++
              (List.replicate (n + 1) true ++ [true]) := by simp [List.append_assoc]
          _ = _ := by rw [hrep_f, hrep_t]
      · exfalso
        rcases List.mem_singleton.mp h2 with h2
        have hout : List.map symbol.terminal u ++ [symbol.nonterminal C] ++
            List.map symbol.terminal v =
            [symbol.terminal false, symbol.terminal false, symbol.terminal true] :=
          congrArg grule.output_string h2
        have hmem : (symbol.nonterminal C : symbol Bool Unit) ∈
            [symbol.terminal false, symbol.terminal false, symbol.terminal true] := by
          rw [← hout]; simp
        simp at hmem

private lemma quotientLeftBlock_complete (n : ℕ) :
    grammar_derives quotientLeftBlockGrammar [symbol.nonterminal ()]
      ((List.replicate (2 * (n + 1)) false ++ List.replicate (n + 1) true).map
        symbol.terminal) := by
  induction n with
  | zero =>
      exact grammar_deri_of_tran
        ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), [], [], by simp, by simp⟩
  | succ n ih =>
      have hstep : grammar_derives quotientLeftBlockGrammar [symbol.nonterminal ()]
          ([symbol.terminal false, symbol.terminal false] ++ [symbol.nonterminal ()] ++
            [symbol.terminal true]) :=
        grammar_deri_of_tran ⟨_, List.mem_cons_self .., [], [], by simp, by simp⟩
      have hctx := deri_ctx
        (p := [symbol.terminal false, symbol.terminal false])
        (q := [symbol.terminal true]) ih
      have htot := grammar_deri_of_deri_deri hstep hctx
      have hrep_f : List.replicate (2 * (n + 1 + 1)) false =
          [false, false] ++ List.replicate (2 * (n + 1)) false := by
        rw [show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega, List.replicate_add]
        rfl
      have hrep_t : List.replicate (n + 1 + 1) true =
          List.replicate (n + 1) true ++ [true] :=
        List.replicate_succ'
      rw [hrep_f, hrep_t]
      simpa [List.map_append, List.append_assoc] using htot

/-- `quotientLeftBlock` is linear. -/
public theorem quotientLeftBlock_is_Linear : is_Linear quotientLeftBlock := by
  refine ⟨quotientLeftBlockGrammar, quotientLeftBlockGrammar_linear, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨s⟩ := exists_spine quotientLeftBlockGrammar_linear hw
    exact quotientLeftBlock_spine_sound s
  · rintro ⟨n, rfl⟩
    exact quotientLeftBlock_complete n

/-- `quotientLeftBlock` is ultralinear. -/
public theorem quotientLeftBlock_is_Ultralinear : is_Ultralinear quotientLeftBlock :=
  is_Linear_imp_is_Ultralinear quotientLeftBlock_is_Linear

end LeftBlockLinear

section NonClosureUnderStar

variable {T : Type}

private lemma kstar_map_eq {α β : Type} (f : α → β) (L : Language α) :
    KStar.kstar (Language.map f L) = Language.map f (KStar.kstar L) := by
  refine Language.ext fun w => ?_
  constructor
  · intro hw
    rw [Language.mem_kstar] at hw
    obtain ⟨blks, rfl, hblks⟩ := hw
    induction blks with
    | nil =>
        refine ⟨[], ?_, rfl⟩
        change ([] : List α) ∈ KStar.kstar L
        rw [Language.mem_kstar]
        exact ⟨[], rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
    | cons b rest ih =>
        obtain ⟨u, hu, hbu⟩ := hblks b (List.mem_cons_self ..)
        obtain ⟨v, hv, hrest_v⟩ := ih fun x hx => hblks x (List.mem_cons_of_mem _ hx)
        change v ∈ KStar.kstar L at hv
        rw [Language.mem_kstar] at hv
        obtain ⟨us, rfl, hus⟩ := hv
        refine ⟨u ++ us.flatten, ?_, ?_⟩
        · change u ++ us.flatten ∈ KStar.kstar L
          rw [Language.mem_kstar]
          refine ⟨u :: us, rfl, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hu
          · exact hus x hx'
        · simp [List.map_append, hbu, hrest_v]
  · rintro ⟨v, hv, rfl⟩
    change v ∈ KStar.kstar L at hv
    rw [Language.mem_kstar] at hv ⊢
    obtain ⟨us, rfl, hus⟩ := hv
    refine ⟨us.map (List.map f), List.map_flatten, ?_⟩
    intro b hb
    obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hb
    exact ⟨u, hus u hu_mem, rfl⟩

/-- Ultralinear languages are **not** closed under Kleene star over any alphabet
admitting `Bool ↪ T`. -/
public theorem Ultralinear_not_closedUnderKleeneStar_of_embedding (e : Bool ↪ T) :
    ¬ ClosedUnderKleeneStar (@is_Ultralinear T) := by
  intro hstar
  have hL : is_Ultralinear (Language.map e quotientLeftBlock) :=
    is_Ultralinear_map quotientLeftBlock_is_Ultralinear e
  have hS : is_Ultralinear (KStar.kstar (Language.map e quotientLeftBlock)) :=
    hstar _ hL
  rw [kstar_map_eq] at hS
  exact map_quotientNumerator_not_is_Ultralinear e hS

/-- Ultralinear languages are **not** closed under Kleene star over every finite
alphabet with at least `2` elements. -/
public theorem Ultralinear_not_closedUnderKleeneStar_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) :
    ¬ ClosedUnderKleeneStar (@is_Ultralinear T) := by
  let b2fin : Bool ↪ Fin 2 :=
    ⟨fun b => if b then 1 else 0, by intro a b h; cases a <;> cases b <;> simp at h ⊢⟩
  exact Ultralinear_not_closedUnderKleeneStar_of_embedding
    (b2fin.trans ((Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding))

end NonClosureUnderStar

end
