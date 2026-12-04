module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Inclusion.Linear
public import Langlib.Classes.Ultralinear.Closure.Concatenation
public import Langlib.Classes.Ultralinear.Closure.Map
public import Langlib.Classes.Linear.Pumping.Pumping
public import Langlib.Classes.Linear.Closure.Concatenation
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # `Linear ⊊ Ultralinear`

Ultralinear languages are closed under concatenation (`Ultralinear_closedUnderConcatenation`),
whereas linear languages are not. Over a binary alphabet (`Bool`, hence any finite alphabet
with `2 ≤ Fintype.card T`), `{0ⁿ⁺¹1ⁿ⁺¹} · {0ᵐ⁺¹1ᵐ⁺¹}` is ultralinear of rank `1`
(concatenation of two linear languages) yet not linear by the linear pumping lemma.
We also provide the `Fin 4` witness `anbncmdm`.
-/

open Language List

section BinaryWitness

/-- Positive equal-count block language `{false^(n+1) ++ true^(n+1) | n : ℕ}` over `Bool`. -/
public def anbnPos : Language Bool :=
  fun w => ∃ n : ℕ, w = List.replicate (n + 1) false ++ List.replicate (n + 1) true

@[reducible]
private def anbnPosGrammar : grammar Bool where
  nt := Unit
  initial := ()
  rules :=
    [⟨[], (), [], [symbol.terminal false, symbol.nonterminal (), symbol.terminal true]⟩,
     ⟨[], (), [], [symbol.terminal false, symbol.terminal true]⟩]

private lemma anbnPosGrammar_linear : grammar_linear anbnPosGrammar := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨rfl, rfl, Or.inr ⟨[false], (), [true], rfl⟩⟩
  · rcases List.mem_singleton.mp hr with rfl
    refine ⟨rfl, rfl, Or.inl ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨false, rfl⟩
    · rcases List.mem_singleton.mp hx with rfl
      exact ⟨true, rfl⟩

private lemma anbnPos_spine_sound :
    ∀ {u_nt : anbnPosGrammar.nt} {w : List Bool},
      Spine anbnPosGrammar u_nt w → w ∈ anbnPos
  | _, _, .last _ m h => by
      rcases List.mem_cons.mp h with h1 | h2
      · exfalso
        have hout : List.map symbol.terminal m =
            [symbol.terminal false, symbol.nonterminal (), symbol.terminal true] :=
          congrArg grule.output_string h1
        have hmem : (symbol.nonterminal () : symbol Bool Unit) ∈ List.map symbol.terminal m := by
          rw [hout]; simp
        simp [List.mem_map] at hmem
      · rcases List.mem_singleton.mp h2 with h2
        have hout : List.map symbol.terminal m =
            [symbol.terminal false, symbol.terminal true] :=
          congrArg grule.output_string h2
        have hinj : Function.Injective (symbol.terminal (T := Bool) (N := Unit)) :=
          fun _ _ hab => by cases hab; rfl
        have hm : m = [false, true] := hinj.list_map hout
        exact ⟨0, hm⟩
  | _, _, .cons _ C u v m h rest => by
      obtain ⟨n, rfl⟩ := anbnPos_spine_sound rest
      rcases List.mem_cons.mp h with h1 | h2
      · have hout : List.map symbol.terminal u ++ [symbol.nonterminal C] ++
            List.map symbol.terminal v =
            List.map symbol.terminal [false] ++ [symbol.nonterminal ()] ++
              List.map symbol.terminal [true] :=
          congrArg grule.output_string h1
        obtain ⟨hu_map, -, hv_map⟩ := eq_of_terminal_sandwich (g := anbnPosGrammar) hout.symm
        have hinj : Function.Injective (symbol.terminal (T := Bool) (N := Unit)) :=
          fun _ _ hab => by cases hab; rfl
        have hu : u = [false] := hinj.list_map hu_map
        have hv : v = [true] := hinj.list_map hv_map
        subst hu hv
        refine ⟨n + 1, ?_⟩
        rw [List.singleton_append, List.cons_append, List.append_assoc, ← List.replicate_succ']
        rfl
      · exfalso
        rcases List.mem_singleton.mp h2 with h2
        have hout : List.map symbol.terminal u ++ [symbol.nonterminal C] ++
            List.map symbol.terminal v =
            [symbol.terminal false, symbol.terminal true] :=
          congrArg grule.output_string h2
        have hmem : (symbol.nonterminal C : symbol Bool Unit) ∈
            [symbol.terminal false, symbol.terminal true] := by
          rw [← hout]; simp
        simp at hmem

private lemma anbnPos_complete (n : ℕ) :
    grammar_derives anbnPosGrammar [symbol.nonterminal ()]
      ((List.replicate (n + 1) false ++ List.replicate (n + 1) true).map symbol.terminal) := by
  induction n with
  | zero =>
      exact grammar_deri_of_tran
        ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), [], [], by simp, by simp⟩
  | succ n ih =>
      have hstep : grammar_derives anbnPosGrammar [symbol.nonterminal ()]
          ([symbol.terminal false] ++ [symbol.nonterminal ()] ++ [symbol.terminal true]) :=
        grammar_deri_of_tran ⟨_, List.mem_cons_self .., [], [], by simp, by simp⟩
      have hctx := deri_ctx (p := [symbol.terminal false]) (q := [symbol.terminal true]) ih
      have htot := grammar_deri_of_deri_deri hstep hctx
      have hrep_t : List.replicate (n + 2) true = List.replicate (n + 1) true ++ [true] := by
        rw [show n + 2 = (n + 1) + 1 by omega, List.replicate_add]
        rfl
      rw [show List.replicate (n + 1 + 1) false = false :: List.replicate (n + 1) false from rfl,
          hrep_t]
      simpa [List.map_append, List.append_assoc] using htot

/-- `anbnPos` is a linear language over `Bool`. -/
public theorem anbnPos_is_Linear : is_Linear anbnPos := by
  refine ⟨anbnPosGrammar, anbnPosGrammar_linear, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨s⟩ := exists_spine anbnPosGrammar_linear hw
    exact anbnPos_spine_sound s
  · rintro ⟨n, rfl⟩
    exact anbnPos_complete n

/-- `anbnPos * anbnPos` is ultralinear (of rank `1`). -/
public theorem anbnPos_mul_is_Ultralinear : is_Ultralinear (anbnPos * anbnPos) :=
  is_Ultralinear_mul
    (is_Linear_imp_is_Ultralinear anbnPos_is_Linear)
    (is_Linear_imp_is_Ultralinear anbnPos_is_Linear)

private lemma replicate_peel_diff (b : Bool) :
    ∀ {m₁ m₂ : ℕ} {r₁ r₂ : List Bool},
      List.replicate m₁ b ++ r₁ = List.replicate m₂ b ++ r₂ →
      (r₁ = [] ∨ ∃ t, r₁ = (!b) :: t) →
      (r₂ = [] ∨ ∃ t, r₂ = (!b) :: t) →
      m₁ = m₂ ∧ r₁ = r₂
  | 0, 0, _, _, heq, _, _ => ⟨rfl, heq⟩
  | 0, m₂ + 1, r₁, _, heq, hr₁, _ => by
      rcases hr₁ with rfl | ⟨t, rfl⟩ <;> cases b <;> simp [List.replicate_succ] at heq
  | m₁ + 1, 0, _, r₂, heq, _, hr₂ => by
      rcases hr₂ with rfl | ⟨t, rfl⟩ <;> cases b <;> simp [List.replicate_succ] at heq
  | m₁ + 1, m₂ + 1, r₁, r₂, heq, hr₁, hr₂ => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hm, hr⟩ := replicate_peel_diff b heq hr₁ hr₂
      exact ⟨by omega, hr⟩

private lemma prefix_of_replicate_append {a : Bool} {p rest tail : List Bool} {N : ℕ}
    (hle : p.length ≤ N)
    (heq : p ++ rest = List.replicate N a ++ tail) :
    p = List.replicate p.length a ∧ rest = List.replicate (N - p.length) a ++ tail := by
  have htake := congrArg (List.take p.length) heq
  rw [List.take_left, List.take_append_of_le_length (by simp [hle]), List.take_replicate,
      Nat.min_eq_left hle] at htake
  have hdrop := congrArg (List.drop p.length) heq
  rw [List.drop_left, List.drop_append_of_le_length (by simp [hle]), List.drop_replicate] at hdrop
  exact ⟨htake, hdrop⟩

private lemma suffix_of_append_replicate {a : Bool} {init s : List Bool} {pre : List Bool} {N : ℕ}
    (hle : s.length ≤ N)
    (heq : init ++ s = pre ++ List.replicate N a) :
    s = List.replicate s.length a ∧ init = pre ++ List.replicate (N - s.length) a := by
  have hrev : s.reverse ++ init.reverse = List.replicate N a ++ pre.reverse := by
    have h1 := congrArg List.reverse heq
    simpa [List.reverse_append, List.reverse_replicate] using h1
  have hlen_rev : s.reverse.length ≤ N := by simpa using hle
  obtain ⟨hs_rev, hinit_rev⟩ := prefix_of_replicate_append hlen_rev hrev
  have hs : s = List.replicate s.length a := by
    have h1 := congrArg List.reverse hs_rev
    simpa [List.reverse_replicate] using h1
  have hinit : init = pre ++ List.replicate (N - s.length) a := by
    have h1 := congrArg List.reverse hinit_rev
    simpa [List.reverse_append, List.reverse_replicate] using h1
  exact ⟨hs, hinit⟩

/-- `anbnPos * anbnPos` is **not** linear over `Bool`. -/
public theorem anbnPos_mul_not_is_Linear : ¬ is_Linear (anbnPos * anbnPos) := by
  intro hlin
  obtain ⟨p, hp⟩ := hlin.pumping
  let N := p + 1
  let w := List.replicate N false ++ List.replicate N true ++
           List.replicate N false ++ List.replicate N true
  have hw_mem : w ∈ anbnPos * anbnPos :=
    Language.mem_mul.mpr ⟨_, ⟨p, rfl⟩, _, ⟨p, rfl⟩, by simp [w, N, List.append_assoc]⟩
  have hw_len : w.length ≥ p := by
    simp [w, N]
    omega
  obtain ⟨u, v, x, y, z, hw_eq, hvy_pos, huvyz_le, hpump⟩ := hp w hw_mem hw_len
  simp only [List.length_append] at huvyz_le hvy_pos
  have huv_le : (u ++ v).length ≤ N := by simp; omega
  have hyz_le : (y ++ z).length ≤ N := by simp; omega
  have hw_split1 : (u ++ v) ++ (x ++ (y ++ z)) =
      List.replicate N false ++
        (List.replicate N true ++ List.replicate N false ++ List.replicate N true) := by
    simpa [w, List.append_assoc] using hw_eq.symm
  obtain ⟨huv_rep, hxyz_eq⟩ := prefix_of_replicate_append huv_le hw_split1
  have hu_rep : u = List.replicate u.length false := by
    have h1 := congrArg (List.take u.length) huv_rep
    rw [List.take_left, List.take_replicate] at h1
    simpa [Nat.min_eq_left (by simp [List.length_append] : u.length ≤ (u ++ v).length)] using h1
  have hw_split2 : x ++ (y ++ z) =
      (List.replicate (N - (u ++ v).length) false ++
        List.replicate N true ++ List.replicate N false) ++ List.replicate N true := by
    simpa [List.append_assoc] using hxyz_eq
  obtain ⟨hyz_rep, hx_eq⟩ := suffix_of_append_replicate hyz_le hw_split2
  have hz_rep : z = List.replicate z.length true := by
    have h1 := congrArg (List.drop y.length) hyz_rep
    rw [List.drop_left, List.drop_replicate] at h1
    simpa using h1
  have hw0_mem : u ++ x ++ z ∈ anbnPos * anbnPos := by
    simpa [nTimes] using hpump 0
  rw [Language.mem_mul] at hw0_mem
  obtain ⟨w₁, ⟨a, rfl⟩, w₂, ⟨b, rfl⟩, hw0_ab⟩ := hw0_mem
  set m_left := N - (u ++ v).length
  set m_right := N - (y ++ z).length
  have huv_len : u.length + m_left = N - v.length := by
    dsimp only [m_left]; simp only [List.length_append]; omega
  have hyz_len : m_right + z.length = N - y.length := by
    dsimp only [m_right]; simp only [List.length_append]; omega
  have hw0_form : u ++ x ++ z =
      List.replicate (N - v.length) false ++
        (List.replicate N true ++
          (List.replicate N false ++ List.replicate (N - y.length) true)) := by
    have hx_eq' : x =
        List.replicate m_left false ++ List.replicate N true ++
          List.replicate N false ++ List.replicate m_right true := hx_eq
    have h_left : List.replicate u.length false ++ List.replicate m_left false =
        List.replicate (N - v.length) false := by
      rw [← List.replicate_add, huv_len]
    have h_right : List.replicate m_right true ++ List.replicate z.length true =
        List.replicate (N - y.length) true := by
      rw [← List.replicate_add, hyz_len]
    calc u ++ x ++ z
        = List.replicate u.length false ++
          (List.replicate m_left false ++ List.replicate N true ++
            List.replicate N false ++ List.replicate m_right true) ++
          List.replicate z.length true :=
            congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hu_rep hx_eq') hz_rep
      _ = (List.replicate u.length false ++ List.replicate m_left false) ++
          (List.replicate N true ++
            (List.replicate N false ++
              (List.replicate m_right true ++ List.replicate z.length true))) := by
          simp only [List.append_assoc]
      _ = _ := by rw [h_left, h_right]
  rw [hw0_form] at hw0_ab
  simp only [List.append_assoc] at hw0_ab
  have hNy_pos : ∃ k, N - y.length = k + 1 := ⟨p - y.length, by omega⟩
  obtain ⟨kNy, hkNy⟩ := hNy_pos
  obtain ⟨heq1, hrem1⟩ := replicate_peel_diff false hw0_ab
    (Or.inr ⟨_, rfl⟩)
    (Or.inr ⟨_, rfl⟩)
  obtain ⟨heq2, hrem2⟩ := replicate_peel_diff true hrem1
    (Or.inr ⟨_, rfl⟩)
    (Or.inr ⟨_, rfl⟩)
  obtain ⟨heq3, hrem3⟩ := replicate_peel_diff false hrem2
    (Or.inr ⟨_, rfl⟩)
    (Or.inr ⟨_, by rw [hkNy]; rfl⟩)
  have heq4 : b + 1 = N - y.length := by
    have h := congrArg List.length hrem3
    simpa using h
  omega

end BinaryWitness

section GeneralAlphabet

variable {T : Type}

/-- Along any embedding `Bool ↪ T`, `Language.map e (anbnPos * anbnPos)` is ultralinear. -/
public theorem map_anbnPos_mul_is_Ultralinear (e : Bool ↪ T) :
    is_Ultralinear (Language.map e (anbnPos * anbnPos)) :=
  is_Ultralinear_map anbnPos_mul_is_Ultralinear e

/-- Along any embedding `Bool ↪ T`, `Language.map e (anbnPos * anbnPos)` is not linear. -/
public theorem map_anbnPos_mul_not_is_Linear (e : Bool ↪ T) :
    ¬ is_Linear (Language.map e (anbnPos * anbnPos)) :=
  fun h => anbnPos_mul_not_is_Linear (is_Linear_of_map_injective e.injective h)

/-- Along any embedding `Fin 4 ↪ T`, `Language.map e anbncmdm` is ultralinear. -/
public theorem map_anbncmdm_is_Ultralinear (e : Fin 4 ↪ T) :
    is_Ultralinear (Language.map e anbncmdm) := by
  rw [← map_concat_eq_map_anbncmdm e]
  exact is_Ultralinear_mul
    (is_Linear_imp_is_Ultralinear (map_comp_f4_is_Linear e))
    (is_Linear_imp_is_Ultralinear (map_comp_g4_is_Linear e))

/-- `Linear ⊊ Ultralinear` over any alphabet admitting `Bool ↪ T` (`|T| ≥ 2`). -/
public theorem Linear_strict_subclass_Ultralinear_of_embedding (e : Bool ↪ T) :
    (Linear : Set (Language T)) ⊂ (Ultralinear : Set (Language T)) := by
  refine ⟨Linear_subclass_Ultralinear, fun hsub => ?_⟩
  exact map_anbnPos_mul_not_is_Linear e (hsub (map_anbnPos_mul_is_Ultralinear e))

/-- `Linear ⊊ Ultralinear` over every finite alphabet with at least `2` symbols. -/
public theorem Linear_strict_subclass_Ultralinear_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) :
    (Linear : Set (Language T)) ⊂ (Ultralinear : Set (Language T)) := by
  let b2fin : Bool ↪ Fin 2 :=
    ⟨fun b => if b then 1 else 0, by intro a b h; cases a <;> cases b <;> simp at h ⊢⟩
  exact Linear_strict_subclass_Ultralinear_of_embedding
    (b2fin.trans ((Fin.castLEEmb hT).trans (Fintype.equivFin T).symm.toEmbedding))

end GeneralAlphabet

end
