module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Examples.AnBn
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.Linear.Basics.Map
import Langlib.Classes.Linear.Examples.AnBn
import Langlib.Classes.Linear.Pumping.Pumping
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Fin.Basic
@[expose]
public section

/-! # Linear languages are not closed under Kleene star

Over `Bool`, `anbn = {falseⁿ ++ trueⁿ | n ∈ ℕ}` is linear (`anbn_is_Linear`), but its Kleene
star `KStar.kstar anbn` is not linear: applying `is_Linear.pumping` to
`false^(p+1) ++ true^(p+1) ++ false^(p+1) ++ true^(p+1)` confines the pumped pieces `v` and `y`
to the outermost `false` and `true` runs, so pumping down (`n = 0`) breaks the balance of one of
the two `anbn` blocks. Transporting along `Bool ↪ T` yields non-closure over every alphabet with
at least 2 symbols.
-/

open Language

variable {T : Type}

private lemma split_replicate_prefix {α : Type} {a : α} :
    ∀ (p : List α) {q r : List α} {n : ℕ},
      p.length ≤ n →
      p ++ q = List.replicate n a ++ r →
      p = List.replicate p.length a ∧ q = List.replicate (n - p.length) a ++ r
  | [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | _ :: _, _, _, 0, hlen, _ => by simp at hlen
  | x :: p, _, _, n + 1, hlen, h => by
      simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hp, hq⟩ :=
        split_replicate_prefix p (Nat.le_of_succ_le_succ (by simpa using hlen)) h'
      exact ⟨by rw [List.length_cons, List.replicate_succ, ← hp],
        by simpa [Nat.succ_sub_succ_eq_sub] using hq⟩

private lemma eq_of_replicate_false_append_true :
    ∀ {a b : ℕ} {s t : List Bool},
      List.replicate a false ++ (true :: s) = List.replicate b false ++ (true :: t) →
      a = b ∧ s = t
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, _, _, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hab, hst⟩ := eq_of_replicate_false_append_true h
      exact ⟨congrArg Nat.succ hab, hst⟩

private lemma anbn_flatten_leading :
    ∀ (bs : List (List Bool)), (∀ b ∈ bs, b ∈ anbn) →
      bs.flatten = [] ∨
      ∃ (k : ℕ) (rest : List (List Bool)),
        0 < k ∧ (∀ b ∈ rest, b ∈ anbn) ∧
        bs.flatten = List.replicate k false ++ List.replicate k true ++ rest.flatten
  | [], _ => Or.inl rfl
  | b :: bs, hbs => by
      obtain ⟨k, rfl⟩ := hbs b (List.mem_cons_self ..)
      have hbs' : ∀ x ∈ bs, x ∈ anbn := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using anbn_flatten_leading bs hbs'
      · exact Or.inr ⟨k, bs, hk, hbs', by simp [List.append_assoc]⟩

private lemma not_mem_kstar_anbn_of_pumped {P A B : ℕ}
    (hA0 : 0 < A) (hAP : A ≤ P) (hB0 : 0 < B) (_hBP : B ≤ P)
    (hmem :
      List.replicate A false ++ List.replicate P true ++
        List.replicate P false ++ List.replicate B true ∈ KStar.kstar anbn) :
    A = P ∧ B = P := by
  have hP0 : 0 < P := lt_of_lt_of_le hA0 hAP
  rw [Language.mem_kstar] at hmem
  obtain ⟨bs, hflat, hbs⟩ := hmem
  rcases anbn_flatten_leading bs hbs with hempty | ⟨k₁, rest₁, hk₁, hrest₁, hbs_eq⟩
  · exfalso
    rw [hempty] at hflat
    have hlen := congrArg List.length hflat
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  · rw [hbs_eq] at hflat
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hP0)
    obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₁)
    have hflat₁ :
        List.replicate A false ++
          (true :: (List.replicate p' true ++ List.replicate (p' + 1) false ++
            List.replicate B true)) =
        List.replicate (k₁' + 1) false ++
          (true :: (List.replicate k₁' true ++ rest₁.flatten)) := by
      simpa [List.replicate_succ, List.append_assoc] using hflat
    obtain ⟨hAk₁, htail₁⟩ := eq_of_replicate_false_append_true hflat₁
    have h1 :
        List.replicate (p' + 1) true ++
          (List.replicate (p' + 1) false ++ List.replicate B true) =
        List.replicate A true ++ rest₁.flatten := by
      rw [hAk₁]
      simpa [List.replicate_succ, List.append_assoc] using congrArg (true :: ·) htail₁
    have hA_eq : A = p' + 1 := by
      by_contra hne
      have hAlt : A < p' + 1 := lt_of_le_of_ne hAP hne
      have hsplitP :
          List.replicate (p' + 1) true =
            List.replicate A true ++ List.replicate ((p' + 1) - A) true := by
        rw [← List.replicate_add]
        congr 1
        omega
      have htail₁' :
          List.replicate A true ++
            (List.replicate ((p' + 1) - A) true ++
              (List.replicate (p' + 1) false ++ List.replicate B true)) =
          List.replicate A true ++ rest₁.flatten := by
        calc
          List.replicate A true ++
              (List.replicate ((p' + 1) - A) true ++
                (List.replicate (p' + 1) false ++ List.replicate B true))
            = (List.replicate A true ++ List.replicate ((p' + 1) - A) true) ++
                (List.replicate (p' + 1) false ++ List.replicate B true) := by
              rw [List.append_assoc]
          _ = List.replicate (p' + 1) true ++
                (List.replicate (p' + 1) false ++ List.replicate B true) := by
              rw [← hsplitP]
          _ = List.replicate A true ++ rest₁.flatten := h1
      have hrest₁_eq := List.append_cancel_left htail₁'
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show (p' + 1) - A ≠ 0 by omega)
      rw [hd] at hrest₁_eq
      rcases anbn_flatten_leading rest₁ hrest₁ with hnil | ⟨k₂, _, hk₂, _, hk₂_eq⟩
      · rw [hnil] at hrest₁_eq
        simp [List.replicate_succ] at hrest₁_eq
      · obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₂)
        rw [hk₂_eq] at hrest₁_eq
        simp [List.replicate_succ] at hrest₁_eq
    have hrest₁_eq :
        List.replicate (p' + 1) false ++ List.replicate B true = rest₁.flatten := by
      rw [hA_eq] at h1
      exact List.append_cancel_left h1
    rcases anbn_flatten_leading rest₁ hrest₁ with hnil | ⟨k₂, rest₂, hk₂, _, hk₂_eq⟩
    · exfalso
      rw [hnil] at hrest₁_eq
      simp [List.replicate_succ] at hrest₁_eq
    · rw [hk₂_eq] at hrest₁_eq
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₂)
      have hflat₂ :
          List.replicate (p' + 1) false ++ (true :: List.replicate b' true) =
          List.replicate (k₂' + 1) false ++
            (true :: (List.replicate k₂' true ++ rest₂.flatten)) := by
        simpa [List.replicate_succ, List.append_assoc] using hrest₁_eq
      obtain ⟨_, htail₂⟩ := eq_of_replicate_false_append_true hflat₂
      have hlen₂ := congrArg List.length htail₂
      simp only [List.length_replicate, List.length_append] at hlen₂
      exact ⟨hA_eq, by omega⟩

/-- `KStar.kstar anbn` over `Bool` is not linear. -/
public theorem anbn_kstar_not_is_Linear : ¬ is_Linear (KStar.kstar anbn) := by
  intro hLin
  obtain ⟨p, hp⟩ := is_Linear.pumping hLin
  set P := p + 1
  set w : List Bool :=
    List.replicate P false ++ List.replicate P true ++
      List.replicate P false ++ List.replicate P true with hw
  have hwmem : w ∈ KStar.kstar anbn := by
    rw [Language.mem_kstar]
    refine ⟨[List.replicate P false ++ List.replicate P true,
      List.replicate P false ++ List.replicate P true], ?_, ?_⟩
    · simp [hw, List.append_assoc]
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact ⟨P, rfl⟩
  have hwlen : w.length ≥ p := by
    simp only [hw, List.length_append, List.length_replicate]
    omega
  obtain ⟨u, v, x, y, z, hdecomp, hvy, hbound, hpump⟩ := hp w hwmem hwlen
  have huv_le : (u ++ v).length ≤ P := by
    simp only [List.length_append] at hbound ⊢
    omega
  have hyz_le : (y ++ z).length ≤ P := by
    simp only [List.length_append] at hbound ⊢
    omega
  have hdecomp₁ :
      (u ++ v) ++ (x ++ y ++ z) =
        List.replicate P false ++
          (List.replicate P true ++ List.replicate P false ++ List.replicate P true) := by
    simpa [hw, List.append_assoc] using hdecomp.symm
  obtain ⟨huv_eq, hxyz⟩ := split_replicate_prefix (u ++ v) huv_le hdecomp₁
  have huv_eq' : u ++ v = List.replicate (u ++ v).length false ++ [] := by simpa using huv_eq
  obtain ⟨hu_eq, _⟩ := split_replicate_prefix u (by simp) huv_eq'
  have hxyz_rev :
      (y ++ z).reverse ++ x.reverse =
        List.replicate P true ++
          (List.replicate P false ++ List.replicate P true ++
            List.replicate (P - (u ++ v).length) false) := by
    have := congrArg List.reverse hxyz
    simpa [List.reverse_append, List.append_assoc] using this
  have hyz_rev_le : (y ++ z).reverse.length ≤ P := by
    rw [List.length_reverse]
    exact hyz_le
  obtain ⟨hyz_rev_eq, hx_rev⟩ := split_replicate_prefix (y ++ z).reverse hyz_rev_le hxyz_rev
  have hyz_rev_eq' :
      z.reverse ++ y.reverse = List.replicate (y ++ z).reverse.length true ++ [] := by
    simpa [List.reverse_append] using hyz_rev_eq
  obtain ⟨hz_rev_eq, _⟩ := split_replicate_prefix z.reverse (by simp) hyz_rev_eq'
  have hz_eq : z = List.replicate z.length true := by
    have := congrArg List.reverse hz_rev_eq
    simpa using this
  have hx_eq :
      x = List.replicate (P - (u.length + v.length)) false ++ List.replicate P true ++
            List.replicate P false ++ List.replicate (P - (y.length + z.length)) true := by
    have h1 := congrArg List.reverse hx_rev
    rw [List.length_reverse] at h1
    simpa [List.reverse_append, List.append_assoc] using h1
  have hL :
      List.replicate u.length false ++ List.replicate (P - (u.length + v.length)) false =
        List.replicate (P - v.length) false := by
    rw [← List.replicate_add]
    congr 1
    simp only [List.length_append] at huv_le
    omega
  have hR :
      List.replicate (P - (y.length + z.length)) true ++ List.replicate z.length true =
        List.replicate (P - y.length) true := by
    rw [← List.replicate_add]
    congr 1
    simp only [List.length_append] at hyz_le
    omega
  have huxz_eq :
      u ++ x ++ z =
        List.replicate (P - v.length) false ++ List.replicate P true ++
          List.replicate P false ++ List.replicate (P - y.length) true := by
    calc
      u ++ x ++ z
        = List.replicate u.length false ++
            (List.replicate (P - (u.length + v.length)) false ++ List.replicate P true ++
              List.replicate P false ++ List.replicate (P - (y.length + z.length)) true) ++
            List.replicate z.length true :=
          congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hu_eq hx_eq) hz_eq
      _ = (List.replicate u.length false ++
              List.replicate (P - (u.length + v.length)) false) ++
            List.replicate P true ++ List.replicate P false ++
            (List.replicate (P - (y.length + z.length)) true ++
              List.replicate z.length true) := by
          simp only [List.append_assoc]
      _ = _ := by rw [hL, hR]
  have huxz_mem : u ++ x ++ z ∈ KStar.kstar anbn := by
    simpa [nTimes] using hpump 0
  rw [huxz_eq] at huxz_mem
  have hv_lt : v.length < P := by
    simp only [List.length_append] at hbound
    omega
  have hy_lt : y.length < P := by
    simp only [List.length_append] at hbound
    omega
  obtain ⟨hPv, hPy⟩ :=
    not_mem_kstar_anbn_of_pumped (by omega) (by omega) (by omega) (by omega) huxz_mem
  simp only [List.length_append] at hvy
  omega

private lemma map_kstar_eq {α β : Type} (f : α → β) (L : Language α) :
    Language.map f (KStar.kstar L) = KStar.kstar (Language.map f L) := by
  ext w
  simp only [Language.mem_kstar]
  constructor
  · rintro ⟨u, ⟨bs, rfl, hbs⟩, rfl⟩
    refine ⟨bs.map (List.map f), ?_, ?_⟩
    · clear hbs
      induction bs with
      | nil => rfl
      | cons b bs ih =>
          simp only [List.flatten_cons, List.map_append, List.map_cons]
          exact congrArg (List.map f b ++ ·) ih
    · intro b' hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      exact ⟨b, hbs b hb, rfl⟩
  · rintro ⟨bs', rfl, hbs'⟩
    induction bs' with
    | nil => exact ⟨[], ⟨[], rfl, fun _ h => nomatch h⟩, rfl⟩
    | cons b' bs' ih =>
        obtain ⟨b, hb, rfl⟩ := hbs' b' (List.mem_cons_self ..)
        obtain ⟨u, ⟨bs, hu_bs, hbs⟩, hu⟩ :=
          ih (fun x hx => hbs' x (List.mem_cons_of_mem _ hx))
        subst hu_bs
        refine ⟨b ++ bs.flatten, ⟨b :: bs, rfl, fun x hx => ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact hbs x hx
        · simp only [List.map_append, List.flatten_cons, hu]

/-- Over any alphabet with at least 2 elements, there exists a linear language whose Kleene
star is not linear. -/
public theorem exists_Linear_kstar_not_Linear (e : Bool ↪ T) :
    ∃ L : Language T, is_Linear L ∧ ¬ is_Linear (KStar.kstar L) := by
  refine ⟨Language.map e anbn, is_Linear_map anbn_is_Linear e, ?_⟩
  intro hstar
  rw [← map_kstar_eq] at hstar
  exact anbn_kstar_not_is_Linear (is_Linear_of_map_injective e.injective hstar)

/-- Linear languages are **not** closed under Kleene star over any alphabet with at least
2 elements. -/
public theorem Linear_not_closedUnderKleeneStar (e : Bool ↪ T) :
    ¬ ClosedUnderKleeneStar (@is_Linear T) := by
  intro hclosed
  obtain ⟨L, hL, hnot⟩ := exists_Linear_kstar_not_Linear e
  exact hnot (hclosed L hL)

/-- Linear languages are not closed under Kleene star over any finite alphabet with at least
2 elements. -/
public theorem Linear_not_closedUnderKleeneStar_of_card [Fintype T]
    (hT : 2 ≤ Fintype.card T) : ¬ ClosedUnderKleeneStar (@is_Linear T) := by
  let πB : Bool ≃ Fin (Fintype.card Bool) := Fintype.equivFin Bool
  let πT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hBT : Fintype.card Bool ≤ Fintype.card T := by simpa using hT
  exact Linear_not_closedUnderKleeneStar
    (πB.toEmbedding.trans ((Fin.castLEEmb hBT).trans πT.symm.toEmbedding))

end
