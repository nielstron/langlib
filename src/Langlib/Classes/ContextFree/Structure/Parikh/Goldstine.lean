module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Structure.Semilinear
public import Langlib.Classes.ContextFree.Pumping.Pumping
import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose]
public section

/-! # Goldstine's Parse-Tree Theorem for Chomsky Normal Form Grammars

This file proves that the Parikh image of every Chomsky-normal-form grammar is a semilinear set,
following Goldstine's surgical argument on parse trees stratified by their exact set `U` of
occurring nonterminals.

## Main declarations

- `ChomskyNormalFormGrammar.TreeContext` — one-hole parse-tree contexts with plugging and
  composition.
- `ChomskyNormalFormGrammar.treesOfMaxHeight` — finite set of parse trees up to a given height.
- `ChomskyNormalFormGrammar.contextsOfMaxHeight` — finite set of contexts up to a given height.
- `ChomskyNormalFormGrammar.isSemilinearSet_parikhImage` — the Parikh image of any CNF grammar is
  semilinear.
-/

open scoped Pointwise

namespace ChomskyNormalFormGrammar

section Combinatorics

private theorem sum_count_eq_length {α : Type*} [DecidableEq α] {U : Finset α} {l : List α}
    (hl : ∀ x ∈ l, x ∈ U) :
    ∑ a ∈ U, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxU : x ∈ U := hl x List.mem_cons_self
    have hcons : ∀ a, (x :: xs).count a = xs.count a + (if a = x then 1 else 0) := by
      intro a
      by_cases h : a = x
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hcons]
    rw [Finset.sum_add_distrib, ih (fun y hy => hl y (List.mem_cons_of_mem x hy)),
      Finset.sum_ite_eq' U x (fun _ => 1)]
    simp [hxU]

private theorem exists_count_ge_of_length_gt {α : Type*} [DecidableEq α] {U : Finset α}
    {l : List α} (hl : ∀ x ∈ l, x ∈ U) (k : ℕ) (hlen : U.card * k < l.length) :
    ∃ a ∈ U, k + 1 ≤ l.count a := by
  by_contra! h
  have hsum := sum_count_eq_length hl
  have hle : ∑ a ∈ U, l.count a ≤ ∑ _a ∈ U, k :=
    Finset.sum_le_sum fun a ha => Nat.lt_succ_iff.mp (h a ha)
  simp only [Finset.sum_const, smul_eq_mul] at hle
  omega

private theorem list_eq_take_cons_drop {β : Type*} :
    ∀ (ls : List β) (i : ℕ) (hi : i < ls.length),
      ls = ls.take i ++ ls[i] :: ls.drop (i + 1)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_eq_take_cons_drop xs i hi)

private theorem getElem_mem_take_append_drop_of_ne {β : Type*} :
    ∀ (ls : List β) (k i : ℕ) (hk : k < ls.length) (_hi : i < ls.length) (_hne : k ≠ i),
      ls[k] ∈ ls.take i ++ ls.drop (i + 1)
  | [], _, _, hk, _, _ => by simp at hk
  | _ :: xs, k, 0, hk, _, hne => by
    cases k with
    | zero => exact absurd rfl hne
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp [xs.getElem_mem hk]
  | _ :: _, 0, _ + 1, _, _, _ => by
    simp
  | _ :: xs, k + 1, i + 1, hk, hi, hne => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk hi
    have hne' : k ≠ i := fun h => hne (congrArg Nat.succ h)
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getElem_cons_succ]
    exact List.mem_cons_of_mem _ (getElem_mem_take_append_drop_of_ne xs k i hk hi hne')

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq α] (ntOf : β → Finset α)
    (ls : List β) (x : α) :
    x ∈ ls.foldr (fun K acc => ntOf K ∪ acc) ∅ ↔ ∃ K ∈ ls, x ∈ ntOf K := by
  induction ls with
  | nil => simp
  | cons K Ks ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem exists_split_union_eq {α β : Type*} [DecidableEq α] (ntOf : β → Finset α)
    {U baseSet : Finset α} {A : α} (hAU : A ∈ U) (hAbase : A ∈ baseSet)
    (Ks : List β) (hlen : Ks.length = U.card)
    (hU : U = baseSet ∪ Ks.foldr (fun K acc => ntOf K ∪ acc) ∅) :
    ∃ Ks₁ K Ks₂,
      Ks = Ks₁ ++ K :: Ks₂ ∧
      U = baseSet ∪ (Ks₁ ++ Ks₂).foldr (fun K' acc => ntOf K' ∪ acc) ∅ := by
  classical
  let rest (i : Fin Ks.length) : List β := Ks.take i.1 ++ Ks.drop (i.1 + 1)
  by_cases hgood : ∃ i : Fin Ks.length,
      U = baseSet ∪ (rest i).foldr (fun K' acc => ntOf K' ∪ acc) ∅
  · rcases hgood with ⟨i, hi⟩
    exact ⟨Ks.take i.1, Ks[i.1], Ks.drop (i.1 + 1), list_eq_take_cons_drop Ks i.1 i.2, hi⟩
  · push Not at hgood
    have hsub : ∀ i : Fin Ks.length,
        baseSet ∪ (rest i).foldr (fun K' acc => ntOf K' ∪ acc) ∅ ⊆ U := by
      intro i x hx
      rw [hU]
      rcases Finset.mem_union.mp hx with hxb | hxr
      · exact Finset.mem_union_left _ hxb
      · apply Finset.mem_union_right
        rw [mem_foldr_union_iff] at hxr ⊢
        rcases hxr with ⟨K', hK', hxK'⟩
        have hmemKs : K' ∈ Ks := by
          rw [list_eq_take_cons_drop Ks i.1 i.2]
          rcases List.mem_append.mp hK' with h₁ | h₂
          · exact List.mem_append_left _ h₁
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₂)
        exact ⟨K', hmemKs, hxK'⟩
    have hex : ∀ i : Fin Ks.length,
        ∃ b ∈ U, b ∉ baseSet ∪ (rest i).foldr (fun K' acc => ntOf K' ∪ acc) ∅ := by
      intro i
      by_contra! hall
      exact hgood i (Finset.Subset.antisymm hall (hsub i))
    let b (i : Fin Ks.length) : α := Classical.choose (hex i)
    have hb_mem (i : Fin Ks.length) : b i ∈ U := (Classical.choose_spec (hex i)).1
    have hb_not (i : Fin Ks.length) :
        b i ∉ baseSet ∪ (rest i).foldr (fun K' acc => ntOf K' ∪ acc) ∅ :=
      (Classical.choose_spec (hex i)).2
    have hb_erase (i : Fin Ks.length) : b i ∈ U.erase A := by
      rw [Finset.mem_erase]
      refine ⟨?_, hb_mem i⟩
      intro hEq
      apply hb_not i
      rw [hEq]
      exact Finset.mem_union_left _ hAbase
    have hb_only (i : Fin Ks.length) : b i ∈ ntOf Ks[i.1] := by
      have hmemU := hb_mem i
      rw [hU] at hmemU
      rcases Finset.mem_union.mp hmemU with hxb | hxr
      · exact absurd (Finset.mem_union_left _ hxb) (hb_not i)
      · rw [mem_foldr_union_iff] at hxr
        rcases hxr with ⟨K', hK', hxK'⟩
        rcases List.mem_iff_getElem.mp hK' with ⟨k, hk, rfl⟩
        by_cases hki : k = i.1
        · subst hki; exact hxK'
        · exfalso
          apply hb_not i
          apply Finset.mem_union_right
          rw [mem_foldr_union_iff]
          exact ⟨Ks[k], getElem_mem_take_append_drop_of_ne Ks k i.1 hk i.2 hki, hxK'⟩
    let f : Fin Ks.length → { x // x ∈ U.erase A } := fun i => ⟨b i, hb_erase i⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have hbij : b i = b j := congrArg Subtype.val hij
      by_contra hne
      have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h.symm)
      apply hb_not i
      apply Finset.mem_union_right
      rw [mem_foldr_union_iff]
      refine ⟨Ks[j.1], getElem_mem_take_append_drop_of_ne Ks j.1 i.1 j.2 i.2 hne_val, ?_⟩
      rw [hbij]
      exact hb_only j
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hAU] at hcard
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨A, hAU⟩
    omega

end Combinatorics

section ParseTreeSurgery

universe uN uT
variable {T : Type uT} {g : ChomskyNormalFormGrammar.{uN, uT} T}

/-- Total number of nodes in a CNF parse tree. -/
public def parseTree.treeSize {A : g.NT} : g.parseTree A → ℕ
  | .leaf _ _ => 1
  | .node t₁ t₂ _ => t₁.treeSize + t₂.treeSize + 1

public theorem parseTree.treeSize_pos {A : g.NT} (t : g.parseTree A) : 0 < t.treeSize := by
  cases t <;> simp [parseTree.treeSize]

/-- Finite set of all nonterminals labeling nodes of a CNF parse tree. -/
public def parseTree.treeNT [DecidableEq g.NT] {A : g.NT} : g.parseTree A → Finset g.NT
  | .leaf _ _ => {A}
  | .node t₁ t₂ _ => insert A (t₁.treeNT ∪ t₂.treeNT)

public theorem parseTree.root_mem_treeNT [DecidableEq g.NT] {A : g.NT} (t : g.parseTree A) :
    A ∈ t.treeNT := by
  cases t <;> simp [parseTree.treeNT]

public theorem parseTree.treeNT_subset_generators [DecidableEq g.NT] {A : g.NT}
    (t : g.parseTree A) :
    t.treeNT ⊆ g.generators := by
  induction t with
  | @leaf n _ hnt =>
    intro y hy
    simp only [parseTree.treeNT, Finset.mem_singleton] at hy
    subst hy
    exact input_mem_generators hnt
  | @node n _ _ _ _ hnc ih₁ ih₂ =>
    intro y hy
    simp only [parseTree.treeNT, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | h₁ | h₂
    · exact input_mem_generators hnc
    · exact ih₁ h₁
    · exact ih₂ h₂

/-- A one-hole parse-tree context with outer root `A` and hole nonterminal `B`. -/
public inductive TreeContext (g : ChomskyNormalFormGrammar.{uN, uT} T) :
    g.NT → g.NT → Type (max uN uT) where
  | hole (A : g.NT) : TreeContext g A A
  | left {n c₁ c₂ B : g.NT} (C : TreeContext g c₁ B) (t₂ : g.parseTree c₂)
      (hnc : ChomskyNormalFormRule.node n c₁ c₂ ∈ g.rules) : TreeContext g n B
  | right {n c₁ c₂ B : g.NT} (t₁ : g.parseTree c₁) (C : TreeContext g c₂ B)
      (hnc : ChomskyNormalFormRule.node n c₁ c₂ ∈ g.rules) : TreeContext g n B

namespace TreeContext

/-- Plug a parse tree `t : g.parseTree B` into the hole of a context `C : TreeContext g A B`. -/
public def plug {A B : g.NT} : TreeContext g A B → g.parseTree B → g.parseTree A
  | .hole _, t => t
  | .left C t₂ hnc, t => .node (C.plug t) t₂ hnc
  | .right t₁ C hnc, t => .node t₁ (C.plug t) hnc

/-- Compose two contexts `C₁ : TreeContext g A B` and `C₂ : TreeContext g B D`. -/
public def comp {A B D : g.NT} : TreeContext g A B → TreeContext g B D → TreeContext g A D
  | .hole _, C₂ => C₂
  | .left C₁ t₂ hnc, C₂ => .left (C₁.comp C₂) t₂ hnc
  | .right t₁ C₁ hnc, C₂ => .right t₁ (C₁.comp C₂) hnc

@[simp]
public theorem plug_comp {A B D : g.NT} (C₁ : TreeContext g A B) (C₂ : TreeContext g B D)
    (t : g.parseTree D) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole _ => rfl
  | left _ _ _ ih => simp [comp, plug, ih]
  | right _ _ _ ih => simp [comp, plug, ih]

/-- Number of nodes added by a context around its hole. -/
public def contextSize {A B : g.NT} : TreeContext g A B → ℕ
  | .hole _ => 0
  | .left C t₂ _ => C.contextSize + t₂.treeSize + 1
  | .right t₁ C _ => t₁.treeSize + C.contextSize + 1

@[simp]
public theorem treeSize_plug {A B : g.NT} (C : TreeContext g A B) (t : g.parseTree B) :
    (C.plug t).treeSize = C.contextSize + t.treeSize := by
  induction C with
  | hole _ => simp [plug, contextSize]
  | left _ _ _ ih => simp [plug, contextSize, parseTree.treeSize, ih]; omega
  | right _ _ _ ih => simp [plug, contextSize, parseTree.treeSize, ih]; omega

@[simp]
public theorem contextSize_comp {A B D : g.NT} (C₁ : TreeContext g A B) (C₂ : TreeContext g B D) :
    (C₁.comp C₂).contextSize = C₁.contextSize + C₂.contextSize := by
  induction C₁ with
  | hole _ => simp [comp, contextSize]
  | left _ _ _ ih => simp [comp, contextSize, ih]; omega
  | right _ _ _ ih => simp [comp, contextSize, ih]; omega

/-- Height of a context (ignoring what is plugged into the hole). -/
public def contextHeight {A B : g.NT} : TreeContext g A B → ℕ
  | .hole _ => 0
  | .left C t₂ _ => max C.contextHeight t₂.height + 1
  | .right t₁ C _ => max t₁.height C.contextHeight + 1

public theorem contextHeight_le_plug_height {A B : g.NT} (C : TreeContext g A B)
    (t : g.parseTree B) :
    C.contextHeight ≤ (C.plug t).height := by
  induction C with
  | hole _ => simp [contextHeight]
  | left _ _ _ ih =>
    simp only [contextHeight, plug, parseTree.height]
    exact Nat.add_le_add_right (max_le_max (ih t) le_rfl) 1
  | right _ _ _ ih =>
    simp only [contextHeight, plug, parseTree.height]
    exact Nat.add_le_add_right (max_le_max le_rfl (ih t)) 1

public theorem tree_height_le_plug_height {A B : g.NT} (C : TreeContext g A B)
    (t : g.parseTree B) :
    t.height ≤ (C.plug t).height := by
  induction C with
  | hole _ => rfl
  | left _ _ _ ih =>
    simp only [plug, parseTree.height]
    exact Nat.le_succ_of_le ((ih t).trans (le_max_left _ _))
  | right _ _ _ ih =>
    simp only [plug, parseTree.height]
    exact Nat.le_succ_of_le ((ih t).trans (le_max_right _ _))

/-- Nonterminals occurring in the context itself (excluding the hole). -/
public def contextNT [DecidableEq g.NT] {A B : g.NT} : TreeContext g A B → Finset g.NT
  | .hole _ => ∅
  | .left (n := n) C t₂ _ => insert n (C.contextNT ∪ t₂.treeNT)
  | .right (n := n) t₁ C _ => insert n (t₁.treeNT ∪ C.contextNT)

@[simp]
public theorem treeNT_plug [DecidableEq g.NT] {A B : g.NT} (C : TreeContext g A B)
    (t : g.parseTree B) :
    (C.plug t).treeNT = C.contextNT ∪ t.treeNT := by
  induction C with
  | hole _ => simp [plug, contextNT]
  | left _ _ _ ih =>
    simp only [plug, parseTree.treeNT, contextNT, ih]
    ext x; simp; tauto
  | right _ _ _ ih =>
    simp only [plug, parseTree.treeNT, contextNT, ih]
    ext x; simp

@[simp]
public theorem contextNT_comp [DecidableEq g.NT] {A B D : g.NT}
    (C₁ : TreeContext g A B) (C₂ : TreeContext g B D) :
    (C₁.comp C₂).contextNT = C₁.contextNT ∪ C₂.contextNT := by
  induction C₁ with
  | hole _ => simp [comp, contextNT]
  | left _ _ _ ih =>
    simp only [comp, contextNT, ih]
    ext x; simp; tauto
  | right _ _ _ ih =>
    simp only [comp, contextNT, ih]
    ext x; simp

public theorem root_mem_contextNT_of_pos [DecidableEq g.NT] {A B : g.NT} (C : TreeContext g A B)
    (hpos : 0 < C.contextSize) :
    A ∈ C.contextNT := by
  cases C with
  | hole _ => simp [contextSize] at hpos
  | left _ _ _ => simp [contextNT]
  | right _ _ _ => simp [contextNT]

/-- Parikh vector of the terminal yield contributed by the collar of `C` around its hole. -/
public def collarParikh [DecidableEq T] {A B : g.NT} : TreeContext g A B → (T → ℕ)
  | .hole _ => 0
  | .left C t₂ _ => C.collarParikh + parikhVector t₂.yield
  | .right t₁ C _ => parikhVector t₁.yield + C.collarParikh

@[simp]
public theorem parikhVector_plug [DecidableEq T] {A B : g.NT} (C : TreeContext g A B)
    (t : g.parseTree B) :
    parikhVector (C.plug t).yield = C.collarParikh + parikhVector t.yield := by
  induction C with
  | hole _ => simp [plug, collarParikh]
  | left _ _ _ ih =>
    simp only [plug, parseTree.yield, parikhVector_append, collarParikh, ih]
    rw [add_right_comm]
  | right _ _ _ ih =>
    simp only [plug, parseTree.yield, parikhVector_append, collarParikh, ih, add_assoc]

@[simp]
public theorem collarParikh_comp [DecidableEq T] {A B D : g.NT}
    (C₁ : TreeContext g A B) (C₂ : TreeContext g B D) :
    (C₁.comp C₂).collarParikh = C₁.collarParikh + C₂.collarParikh := by
  induction C₁ with
  | hole _ => simp [comp, collarParikh]
  | left _ _ _ ih =>
    simp only [comp, collarParikh, ih]
    rw [add_right_comm]
  | right _ _ _ ih =>
    simp only [comp, collarParikh, ih, add_assoc]

end TreeContext

/-! ### Fold helpers over homogeneous context chains -/

private theorem contextNT_foldr_comp [DecidableEq g.NT] {A : g.NT}
    (Ks : List (TreeContext g A A)) :
    (Ks.foldr TreeContext.comp (.hole A)).contextNT =
      Ks.foldr (fun K acc => K.contextNT ∪ acc) ∅ := by
  induction Ks with
  | nil => simp [TreeContext.contextNT]
  | cons _ _ ih => simp [ih]

private theorem contextSize_foldr_comp {A : g.NT} (Ks : List (TreeContext g A A)) :
    (Ks.foldr TreeContext.comp (.hole A)).contextSize = (Ks.map TreeContext.contextSize).sum := by
  induction Ks with
  | nil => simp [TreeContext.contextSize]
  | cons _ _ ih => simp [ih]

private theorem collarParikh_foldr_comp [DecidableEq T] {A : g.NT}
    (Ks : List (TreeContext g A A)) :
    (Ks.foldr TreeContext.comp (.hole A)).collarParikh = (Ks.map TreeContext.collarParikh).sum := by
  induction Ks with
  | nil => simp [TreeContext.collarParikh]
  | cons _ _ ih => simp [ih]

/-! ### Finite enumeration of bounded-height parse trees and contexts -/

/-- The finite set of all CNF parse trees of root `A` with `height ≤ H`. -/
public noncomputable def treesOfMaxHeight (g : ChomskyNormalFormGrammar.{uN, uT} T) :
    ℕ → ∀ A : g.NT, Finset (g.parseTree A)
  | 0, _ => ∅
  | H + 1, A => by
    classical
    let leafTrees : Finset (g.parseTree A) :=
      g.rules.attach.biUnion fun ⟨r, hr⟩ =>
        match r, hr with
        | .leaf n t, hr => if h : n = A then {h ▸ parseTree.leaf t hr} else ∅
        | .node _ _ _, _ => ∅
    let nodeTrees : Finset (g.parseTree A) :=
      g.rules.attach.biUnion fun ⟨r, hr⟩ =>
        match r, hr with
        | .leaf _ _, _ => ∅
        | .node n c₁ c₂, hr =>
          if h : n = A then
            (treesOfMaxHeight g H c₁).biUnion fun t₁ =>
              (treesOfMaxHeight g H c₂).image fun t₂ =>
                h ▸ parseTree.node t₁ t₂ hr
          else ∅
    exact leafTrees ∪ nodeTrees

public theorem mem_treesOfMaxHeight_iff (g : ChomskyNormalFormGrammar.{uN, uT} T) :
    ∀ (H : ℕ) {A : g.NT} (t : g.parseTree A),
      t ∈ treesOfMaxHeight g H A ↔ t.height ≤ H
  | 0, _, t => by
    have hpos := t.height_pos
    simp only [treesOfMaxHeight, Finset.notMem_empty, false_iff]
    omega
  | H + 1, A, t => by
    classical
    simp only [treesOfMaxHeight, Finset.mem_union]
    constructor
    · rintro (hleaf | hnode)
      · rcases Finset.mem_biUnion.mp hleaf with ⟨⟨r, hr⟩, _, hmem⟩
        cases r with
        | leaf n x =>
          by_cases h : n = A
          · subst h
            simp only [↓reduceDIte, Finset.mem_singleton] at hmem
            subst hmem
            simp [parseTree.height]
          · simp [h] at hmem
        | node _ _ _ => simp at hmem
      · rcases Finset.mem_biUnion.mp hnode with ⟨⟨r, hr⟩, _, hmem⟩
        cases r with
        | leaf _ _ => simp at hmem
        | node n c₁ c₂ =>
          by_cases h : n = A
          · subst h
            simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image] at hmem
            rcases hmem with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
            have ih₁ := (mem_treesOfMaxHeight_iff g H t₁).mp ht₁
            have ih₂ := (mem_treesOfMaxHeight_iff g H t₂).mp ht₂
            simp only [parseTree.height]
            omega
          · simp [h] at hmem
    · intro hle
      cases t with
      | leaf x hr =>
        left
        refine Finset.mem_biUnion.mpr ⟨⟨.leaf A x, hr⟩, Finset.mem_attach _ _, ?_⟩
        simp
      | @node _ c₁ c₂ t₁ t₂ hr =>
        right
        simp only [parseTree.height] at hle
        have ht₁ : t₁ ∈ treesOfMaxHeight g H c₁ :=
          (mem_treesOfMaxHeight_iff g H t₁).mpr (by omega)
        have ht₂ : t₂ ∈ treesOfMaxHeight g H c₂ :=
          (mem_treesOfMaxHeight_iff g H t₂).mpr (by omega)
        refine Finset.mem_biUnion.mpr ⟨⟨.node A c₁ c₂, hr⟩, Finset.mem_attach _ _, ?_⟩
        simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩

/-- The finite set of all one-hole contexts `TreeContext g A B` with `contextHeight ≤ H`. -/
public noncomputable def contextsOfMaxHeight (g : ChomskyNormalFormGrammar.{uN, uT} T) (B : g.NT) :
    ℕ → ∀ A : g.NT, Finset (TreeContext g A B)
  | 0, A => by
    classical
    exact if h : B = A then {h ▸ TreeContext.hole B} else ∅
  | H + 1, A => by
    classical
    let holes : Finset (TreeContext g A B) :=
      if h : B = A then {h ▸ TreeContext.hole B} else ∅
    let lefts : Finset (TreeContext g A B) :=
      g.rules.attach.biUnion fun ⟨r, hr⟩ =>
        match r, hr with
        | .leaf _ _, _ => ∅
        | .node n c₁ c₂, hr =>
          if h : n = A then
            (contextsOfMaxHeight g B H c₁).biUnion fun C' =>
              (treesOfMaxHeight g H c₂).image fun t₂ =>
                h ▸ TreeContext.left C' t₂ hr
          else ∅
    let rights : Finset (TreeContext g A B) :=
      g.rules.attach.biUnion fun ⟨r, hr⟩ =>
        match r, hr with
        | .leaf _ _, _ => ∅
        | .node n c₁ c₂, hr =>
          if h : n = A then
            (treesOfMaxHeight g H c₁).biUnion fun t₁ =>
              (contextsOfMaxHeight g B H c₂).image fun C' =>
                h ▸ TreeContext.right t₁ C' hr
          else ∅
    exact holes ∪ (lefts ∪ rights)

public theorem mem_contextsOfMaxHeight_iff (g : ChomskyNormalFormGrammar.{uN, uT} T) (B : g.NT) :
    ∀ (H : ℕ) {A : g.NT} (C : TreeContext g A B),
      C ∈ contextsOfMaxHeight g B H A ↔ C.contextHeight ≤ H
  | 0, A, C => by
    classical
    simp only [contextsOfMaxHeight]
    constructor
    · intro hmem
      by_cases h : B = A
      · subst h
        simp only [↓reduceDIte, Finset.mem_singleton] at hmem
        subst hmem
        simp [TreeContext.contextHeight]
      · simp [h] at hmem
    · intro hle
      cases C with
      | hole _ => simp
      | left _ _ _ => simp [TreeContext.contextHeight] at hle
      | right _ _ _ => simp [TreeContext.contextHeight] at hle
  | H + 1, A, C => by
    classical
    simp only [contextsOfMaxHeight, Finset.mem_union]
    constructor
    · rintro (hhole | hleft | hright)
      · by_cases h : B = A
        · subst h
          simp only [↓reduceDIte, Finset.mem_singleton] at hhole
          subst hhole
          simp [TreeContext.contextHeight]
        · simp [h] at hhole
      · rcases Finset.mem_biUnion.mp hleft with ⟨⟨r, hr⟩, _, hmem⟩
        cases r with
        | leaf _ _ => simp at hmem
        | node n c₁ c₂ =>
          by_cases h : n = A
          · subst h
            simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image] at hmem
            rcases hmem with ⟨C', hC', t₂, ht₂, rfl⟩
            have ihC := (mem_contextsOfMaxHeight_iff g B H C').mp hC'
            have iht := (mem_treesOfMaxHeight_iff g H t₂).mp ht₂
            simp only [TreeContext.contextHeight]
            omega
          · simp [h] at hmem
      · rcases Finset.mem_biUnion.mp hright with ⟨⟨r, hr⟩, _, hmem⟩
        cases r with
        | leaf _ _ => simp at hmem
        | node n c₁ c₂ =>
          by_cases h : n = A
          · subst h
            simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image] at hmem
            rcases hmem with ⟨t₁, ht₁, C', hC', rfl⟩
            have iht := (mem_treesOfMaxHeight_iff g H t₁).mp ht₁
            have ihC := (mem_contextsOfMaxHeight_iff g B H C').mp hC'
            simp only [TreeContext.contextHeight]
            omega
          · simp [h] at hmem
    · intro hle
      cases C with
      | hole _ =>
        left
        simp
      | @left _ c₁ c₂ _ C' t₂ hr =>
        right; left
        simp only [TreeContext.contextHeight] at hle
        have hC' : C' ∈ contextsOfMaxHeight g B H c₁ :=
          (mem_contextsOfMaxHeight_iff g B H C').mpr (by omega)
        have ht₂ : t₂ ∈ treesOfMaxHeight g H c₂ :=
          (mem_treesOfMaxHeight_iff g H t₂).mpr (by omega)
        refine Finset.mem_biUnion.mpr ⟨⟨.node A c₁ c₂, hr⟩, Finset.mem_attach _ _, ?_⟩
        simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨C', hC', t₂, ht₂, rfl⟩
      | @right _ c₁ c₂ _ t₁ C' hr =>
        right; right
        simp only [TreeContext.contextHeight] at hle
        have ht₁ : t₁ ∈ treesOfMaxHeight g H c₁ :=
          (mem_treesOfMaxHeight_iff g H t₁).mpr (by omega)
        have hC' : C' ∈ contextsOfMaxHeight g B H c₂ :=
          (mem_contextsOfMaxHeight_iff g B H C').mpr (by omega)
        refine Finset.mem_biUnion.mpr ⟨⟨.node A c₁ c₂, hr⟩, Finset.mem_attach _ _, ?_⟩
        simp only [↓reduceDIte, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨t₁, ht₁, C', hC', rfl⟩

/-! ### Decomposition and spine extraction -/

private theorem exists_decomp_of_mem_treeNT [DecidableEq g.NT] {A B : g.NT} (t : g.parseTree A)
    (hB : B ∈ t.treeNT) :
    ∃ (C₀ : TreeContext g A B) (t_B : g.parseTree B), t = C₀.plug t_B := by
  induction t with
  | @leaf n x hnt =>
    simp only [parseTree.treeNT, Finset.mem_singleton] at hB
    subst hB
    exact ⟨.hole B, .leaf x hnt, rfl⟩
  | @node n _ _ t₁ t₂ hnc ih₁ ih₂ =>
    simp only [parseTree.treeNT, Finset.mem_insert, Finset.mem_union] at hB
    rcases hB with rfl | h₁ | h₂
    · exact ⟨.hole B, .node t₁ t₂ hnc, rfl⟩
    · rcases ih₁ h₁ with ⟨C₁, t_B, rfl⟩
      exact ⟨.left C₁ t₂ hnc, t_B, rfl⟩
    · rcases ih₂ h₂ with ⟨C₂, t_B, rfl⟩
      exact ⟨.right t₁ C₂ hnc, t_B, rfl⟩

private theorem exists_decomp_exact_height {A : g.NT} (t : g.parseTree A) {K : ℕ}
    (hKpos : 1 ≤ K) (hKle : K ≤ t.height) :
    ∃ (B₀ : g.NT) (C_top : TreeContext g A B₀) (s : g.parseTree B₀),
      t = C_top.plug s ∧ s.height = K := by
  induction t with
  | @leaf n x hnt =>
    simp only [parseTree.height] at hKle
    have hK1 : K = 1 := by omega
    subst hK1
    exact ⟨n, .hole n, .leaf x hnt, rfl, rfl⟩
  | @node n _ _ t₁ t₂ hnc ih₁ ih₂ =>
    by_cases hEq : K = (parseTree.node t₁ t₂ hnc).height
    · exact ⟨n, .hole n, .node t₁ t₂ hnc, rfl, hEq.symm⟩
    · simp only [parseTree.height] at hKle hEq
      have hmax : K ≤ max t₁.height t₂.height := by omega
      rcases le_max_iff.mp hmax with h₁ | h₂
      · rcases ih₁ h₁ with ⟨B₀, C₁, s, rfl, hs⟩
        exact ⟨B₀, .left C₁ t₂ hnc, s, rfl, hs⟩
      · rcases ih₂ h₂ with ⟨B₀, C₂, s, rfl, hs⟩
        exact ⟨B₀, .right t₁ C₂ hnc, s, rfl, hs⟩

private inductive Spine (g : ChomskyNormalFormGrammar.{uN, uT} T) :
    ℕ → g.NT → Type (max uN uT) where
  | base {A : g.NT} (t : g.parseTree A) : Spine g 0 A
  | step {L : ℕ} {A B : g.NT} (C : TreeContext g A B) (hpos : 0 < C.contextSize)
      (rest : Spine g L B) : Spine g (L + 1) A

private def Spine.eval {L : ℕ} {A : g.NT} : Spine g L A → g.parseTree A
  | .base t => t
  | .step C _ rest => C.plug rest.eval

private def Spine.nodes {L : ℕ} {A : g.NT} : Spine g L A → List g.NT
  | .base (A := A) _ => [A]
  | .step (A := A) _ _ rest => A :: rest.nodes

private theorem Spine.nodes_length {L : ℕ} {A : g.NT} (sp : Spine g L A) :
    sp.nodes.length = L + 1 := by
  induction sp with
  | base _ => rfl
  | step _ _ _ ih => simp [Spine.nodes, ih]

private theorem Spine.nodes_subset_treeNT [DecidableEq g.NT] {L : ℕ} {A : g.NT}
    (sp : Spine g L A) :
    ∀ X ∈ sp.nodes, X ∈ sp.eval.treeNT := by
  induction sp with
  | base t =>
    intro X hX
    simp only [Spine.nodes, List.mem_singleton] at hX
    subst hX
    exact t.root_mem_treeNT
  | step C hpos rest ih =>
    intro X hX
    simp only [Spine.nodes, List.mem_cons] at hX
    simp only [Spine.eval, TreeContext.treeNT_plug, Finset.mem_union]
    rcases hX with rfl | hrest
    · left; exact C.root_mem_contextNT_of_pos hpos
    · right; exact ih X hrest

private def spineOfHeight :
    ∀ (L : ℕ) {A : g.NT} (s : g.parseTree A), L + 1 ≤ s.height →
      { sp : Spine g L A // sp.eval = s }
  | 0, _, s, _ => ⟨.base s, rfl⟩
  | _ + 1, _, .leaf _ _, hle => by
    simp [parseTree.height] at hle
  | L + 1, _, .node (c₁ := c₁) (c₂ := c₂) t₁ t₂ hnc, hle => by
    simp only [parseTree.height] at hle
    have hmax : L + 1 ≤ max t₁.height t₂.height := by omega
    by_cases h₁ : L + 1 ≤ t₁.height
    · let ⟨sp', hsp'⟩ := spineOfHeight L t₁ h₁
      refine ⟨.step (.left (.hole c₁) t₂ hnc) (by simp [TreeContext.contextSize]) sp', ?_⟩
      simp [Spine.eval, TreeContext.plug, hsp']
    · have h₂ : L + 1 ≤ t₂.height := by
        rcases le_max_iff.mp hmax with h | h
        · exact absurd h h₁
        · exact h
      let ⟨sp', hsp'⟩ := spineOfHeight L t₂ h₂
      refine ⟨.step (.right t₁ (.hole c₂) hnc) (by simp [TreeContext.contextSize]) sp', ?_⟩
      simp [Spine.eval, TreeContext.plug, hsp']

private theorem Spine.extract_repeats [DecidableEq g.NT] {L : ℕ} {B₀ : g.NT}
    (sp : Spine g L B₀) (A : g.NT) :
    ∀ (k : ℕ), k + 1 ≤ sp.nodes.count A →
      ∃ (C_outer : TreeContext g B₀ A) (Ks : List (TreeContext g A A)) (t_inner : g.parseTree A),
        sp.eval = C_outer.plug ((Ks.foldr TreeContext.comp (.hole A)).plug t_inner) ∧
        Ks.length = k ∧
        ∀ K ∈ Ks, 0 < K.contextSize ∧ K.contextHeight ≤ sp.eval.height := by
  induction sp with
  | @base X t =>
    intro k hcount
    by_cases hXA : X = A
    · subst hXA
      simp only [Spine.nodes, List.count_singleton_self] at hcount
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨.hole X, [], t, rfl, rfl, by simp⟩
    · have hzero : ([X] : List g.NT).count A = 0 := by
        simp [hXA]
      rw [Spine.nodes, hzero] at hcount
      omega
  | @step _ X _ C hpos rest ih =>
    intro k hcount
    by_cases hXA : X = A
    · subst hXA
      cases k with
      | zero =>
        exact ⟨.hole X, [], C.plug rest.eval, rfl, rfl, by simp⟩
      | succ k' =>
        have hcount' : k' + 1 ≤ rest.nodes.count X := by
          simpa [Spine.nodes] using hcount
        rcases ih k' hcount' with ⟨C_outer', Ks', t_inner, heval, hlen, hKs'⟩
        let K₀ : TreeContext g X X := C.comp C_outer'
        have heval_sp : (Spine.step C hpos rest).eval =
            K₀.plug ((Ks'.foldr TreeContext.comp (.hole X)).plug t_inner) := by
          simp [Spine.eval, heval, K₀]
        refine ⟨.hole X, K₀ :: Ks', t_inner, ?_, by simp [hlen], ?_⟩
        · simpa [TreeContext.plug] using heval_sp
        · intro K hK
          rcases List.mem_cons.mp hK with rfl | hK'
          · refine ⟨?_, ?_⟩
            · simp only [K₀, TreeContext.contextSize_comp]; omega
            · rw [heval_sp]
              exact K₀.contextHeight_le_plug_height _
          · rcases hKs' K hK' with ⟨hKpos, hKht⟩
            exact ⟨hKpos, hKht.trans (C.tree_height_le_plug_height rest.eval)⟩
    · have hcount' : k + 1 ≤ rest.nodes.count A := by
        simpa [Spine.nodes, hXA, Ne.symm hXA] using hcount
      rcases ih k hcount' with ⟨C_outer', Ks, t_inner, heval, hlen, hKs⟩
      refine ⟨C.comp C_outer', Ks, t_inner, ?_, hlen, ?_⟩
      · simp [Spine.eval, heval]
      · intro K hK
        rcases hKs K hK with ⟨hKpos, hKht⟩
        exact ⟨hKpos, hKht.trans (C.tree_height_le_plug_height rest.eval)⟩

/-! ### Surgical reduction and Goldstine's decomposition -/

private noncomputable def baseTrees (g : ChomskyNormalFormGrammar.{uN, uT} T) [DecidableEq g.NT]
    (U : Finset g.NT) : Finset (g.parseTree g.initial) := by
  classical
  exact (treesOfMaxHeight g (U.card * U.card) g.initial).filter fun t => t.treeNT = U

private noncomputable def pumpPeriods (g : ChomskyNormalFormGrammar.{uN, uT} T) [DecidableEq g.NT]
    [DecidableEq T] (U : Finset g.NT) : Finset (T → ℕ) := by
  classical
  exact U.biUnion fun A =>
    ((contextsOfMaxHeight g A (U.card * U.card + 1) A).filter fun C => C.contextNT ⊆ U).image
      TreeContext.collarParikh

private theorem surgical_step [DecidableEq g.NT] [DecidableEq T]
    {U : Finset g.NT} (t : g.parseTree g.initial) (htU : t.treeNT = U)
    (hht : U.card * U.card + 1 ≤ t.height) :
    ∃ (t' : g.parseTree g.initial) (p : T → ℕ),
      t'.treeNT = U ∧
      t'.treeSize < t.treeSize ∧
      p ∈ pumpPeriods g U ∧
      parikhVector t.yield = parikhVector t'.yield + p := by
  classical
  set m := U.card
  rcases exists_decomp_exact_height t (by omega) hht with ⟨B₀, C_top, s, hts, hsht⟩
  let ⟨sp, hsp⟩ := spineOfHeight (m * m) s (by omega)
  have hnodesU : ∀ X ∈ sp.nodes, X ∈ U := by
    intro X hX
    have hmem_s : X ∈ s.treeNT := hsp ▸ sp.nodes_subset_treeNT X hX
    rw [← htU, hts, TreeContext.treeNT_plug]
    exact Finset.mem_union_right _ hmem_s
  have hlen_gt : U.card * m < sp.nodes.length := by
    rw [sp.nodes_length]
    change m * m < m * m + 1
    omega
  rcases exists_count_ge_of_length_gt hnodesU m hlen_gt with ⟨A, hAU, hcount⟩
  rcases sp.extract_repeats A m hcount with ⟨C_mid, Ks, t_inner, heval, hKslen, hKs⟩
  have hs_eq : s = C_mid.plug ((Ks.foldr TreeContext.comp (.hole A)).plug t_inner) :=
    hsp.symm.trans heval
  let C_outer : TreeContext g g.initial A := C_top.comp C_mid
  have ht_eq : t = C_outer.plug ((Ks.foldr TreeContext.comp (.hole A)).plug t_inner) := by
    rw [hts, hs_eq, TreeContext.plug_comp]
  let baseSet : Finset g.NT := C_outer.contextNT ∪ t_inner.treeNT
  have hAbase : A ∈ baseSet := Finset.mem_union_right _ t_inner.root_mem_treeNT
  have hU_decomp : U = baseSet ∪ Ks.foldr (fun K acc => K.contextNT ∪ acc) ∅ := by
    rw [← htU, ht_eq, TreeContext.treeNT_plug, TreeContext.treeNT_plug, contextNT_foldr_comp]
    ext x; simp [baseSet]; tauto
  rcases exists_split_union_eq (fun K : TreeContext g A A => K.contextNT)
      hAU hAbase Ks hKslen hU_decomp with ⟨Ks₁, K, Ks₂, hKs_split, hU_erased⟩
  let t' : g.parseTree g.initial :=
    C_outer.plug (((Ks₁ ++ Ks₂).foldr TreeContext.comp (.hole A)).plug t_inner)
  have ht'_NT : t'.treeNT = U := by
    rw [hU_erased]
    dsimp only [t']
    rw [TreeContext.treeNT_plug, TreeContext.treeNT_plug, contextNT_foldr_comp]
    ext x; simp [baseSet]; tauto
  have hKmem : K ∈ Ks := by
    rw [hKs_split]; simp
  rcases hKs K hKmem with ⟨hKpos, hKht_sp⟩
  have hKht : K.contextHeight ≤ U.card * U.card + 1 := by
    have : sp.eval.height = m * m + 1 := hsp.symm ▸ hsht
    exact hKht_sp.trans (le_of_eq this)
  have hK_NT : K.contextNT ⊆ U := by
    intro x hx
    rw [hU_decomp]
    apply Finset.mem_union_right
    rw [mem_foldr_union_iff]
    exact ⟨K, hKmem, hx⟩
  have ht'_size : t'.treeSize < t.treeSize := by
    have ht'_sz : t'.treeSize = C_outer.contextSize +
        (((Ks₁ ++ Ks₂).map TreeContext.contextSize).sum + t_inner.treeSize) := by
      dsimp only [t']
      rw [TreeContext.treeSize_plug, TreeContext.treeSize_plug, contextSize_foldr_comp]
    have ht_size : t.treeSize = C_outer.contextSize +
        ((Ks.map TreeContext.contextSize).sum + t_inner.treeSize) := by
      rw [ht_eq, TreeContext.treeSize_plug, TreeContext.treeSize_plug, contextSize_foldr_comp]
    rw [ht'_sz, ht_size, hKs_split]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hKp : K.collarParikh ∈ pumpPeriods g U := by
    unfold pumpPeriods
    refine Finset.mem_biUnion.mpr ⟨A, hAU, ?_⟩
    refine Finset.mem_image.mpr ⟨K, ?_, rfl⟩
    rw [Finset.mem_filter, mem_contextsOfMaxHeight_iff]
    exact ⟨hKht, hK_NT⟩
  have ht_parikh : parikhVector t.yield = parikhVector t'.yield + K.collarParikh := by
    have h₁ : parikhVector t.yield = C_outer.collarParikh +
        ((Ks.map TreeContext.collarParikh).sum + parikhVector t_inner.yield) := by
      rw [ht_eq, TreeContext.parikhVector_plug, TreeContext.parikhVector_plug,
        collarParikh_foldr_comp]
    have h₂ : parikhVector t'.yield = C_outer.collarParikh +
        (((Ks₁ ++ Ks₂).map TreeContext.collarParikh).sum + parikhVector t_inner.yield) := by
      dsimp only [t']
      rw [TreeContext.parikhVector_plug, TreeContext.parikhVector_plug, collarParikh_foldr_comp]
    rw [h₁, h₂, hKs_split]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ext a
    simp only [Pi.add_apply]
    omega
  exact ⟨t', K.collarParikh, ht'_NT, ht'_size, hKp, ht_parikh⟩

private theorem goldstine_decomp_aux [DecidableEq g.NT] [DecidableEq T] (U : Finset g.NT) :
    ∀ (n : ℕ) (t : g.parseTree g.initial),
      t.treeSize ≤ n → t.treeNT = U →
      ∃ t₀ ∈ baseTrees g U,
        ∃ d ∈ AddSubmonoid.closure (pumpPeriods g U : Set (T → ℕ)),
          parikhVector t.yield = parikhVector t₀.yield + d
  | 0, t, hsize, _ => by
    have hpos := t.treeSize_pos
    omega
  | n + 1, t, hsize, htU => by
    classical
    by_cases hht : t.height ≤ U.card * U.card
    · have hbase : t ∈ baseTrees g U := by
        unfold baseTrees
        rw [Finset.mem_filter, mem_treesOfMaxHeight_iff]
        exact ⟨hht, htU⟩
      exact ⟨t, hbase, 0, zero_mem _, (add_zero _).symm⟩
    · rcases surgical_step t htU (by omega) with ⟨t', p, ht'U, ht'size, hp, hparikh⟩
      rcases goldstine_decomp_aux U n t' (by omega) ht'U with ⟨t₀, ht₀, d', hd', hd'eq⟩
      refine ⟨t₀, ht₀, d' + p, add_mem hd' (AddSubmonoid.subset_closure hp), ?_⟩
      rw [hparikh, hd'eq, add_assoc]

private theorem goldstine_pump [DecidableEq g.NT] [DecidableEq T] (U : Finset g.NT) {d : T → ℕ}
    (hd : d ∈ AddSubmonoid.closure (pumpPeriods g U : Set (T → ℕ))) :
    ∀ (t : g.parseTree g.initial), t.treeNT = U →
      ∃ t' : g.parseTree g.initial,
        t'.treeNT = U ∧ parikhVector t'.yield = parikhVector t.yield + d := by
  classical
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hd
  · intro p hp t htU
    unfold pumpPeriods at hp
    rcases Finset.mem_biUnion.mp hp with ⟨A, hAU, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨C, hCfilt, rfl⟩
    rcases Finset.mem_filter.mp hCfilt with ⟨_, hC_NT⟩
    have hAt : A ∈ t.treeNT := htU.symm ▸ hAU
    rcases exists_decomp_of_mem_treeNT t hAt with ⟨C₀, t_A, rfl⟩
    let t' : g.parseTree g.initial := C₀.plug (C.plug t_A)
    refine ⟨t', ?_, ?_⟩
    · have ht_NT : C₀.contextNT ∪ t_A.treeNT = U := by
        simpa [TreeContext.treeNT_plug] using htU
      have hsub : C.contextNT ∪ U = U := Finset.union_eq_right.mpr hC_NT
      calc
        t'.treeNT = C₀.contextNT ∪ (C.contextNT ∪ t_A.treeNT) := by
          simp [t', TreeContext.treeNT_plug]
        _ = C.contextNT ∪ (C₀.contextNT ∪ t_A.treeNT) := by
          ext x; simp; tauto
        _ = C.contextNT ∪ U := by rw [ht_NT]
        _ = U := hsub
    · simp only [t', TreeContext.parikhVector_plug]
      rw [← add_assoc, add_right_comm C₀.collarParikh C.collarParikh _, add_assoc]
  · intro t htU
    exact ⟨t, htU, (add_zero _).symm⟩
  · intro d₁ d₂ _ _ ih₁ ih₂ t htU
    rcases ih₁ t htU with ⟨t₁, ht₁U, ht₁p⟩
    rcases ih₂ t₁ ht₁U with ⟨t₂, ht₂U, ht₂p⟩
    exact ⟨t₂, ht₂U, by rw [ht₂p, ht₁p, add_assoc]⟩

end ParseTreeSurgery

section GoldstineMain

universe uN uT
variable {T : Type uT} [DecidableEq T]

/-- **Goldstine's Parse-Tree Theorem**: The Parikh image of the language generated by any
Chomsky-normal-form grammar is semilinear. -/
public theorem isSemilinearSet_parikhImage (g : ChomskyNormalFormGrammar.{uN, uT} T) :
    IsSemilinearSet g.language.parikhImage := by
  classical
  let linSet (U : Finset g.NT) (t₀ : g.parseTree g.initial) : Set (T → ℕ) :=
    (parikhVector t₀.yield + ·) ''
      (AddSubmonoid.closure (pumpPeriods g U : Set (T → ℕ)) : Set (T → ℕ))
  have hEq : g.language.parikhImage =
      ⋃ U ∈ g.generators.powerset, ⋃ t₀ ∈ baseTrees g U, linSet U t₀ := by
    ext v
    simp only [Language.mem_parikhImage, mem_language_iff, Set.mem_iUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Derives.yield hw with ⟨t, rfl⟩
      let U := t.treeNT
      have hUsub : U ⊆ g.generators := t.treeNT_subset_generators
      rcases goldstine_decomp_aux U t.treeSize t le_rfl rfl with ⟨t₀, ht₀, d, hd, hparikh⟩
      exact ⟨U, hUsub, t₀, ht₀, d, hd, hparikh.symm⟩
    · rintro ⟨U, _, t₀, ht₀, d, hd, rfl⟩
      have ht₀U : t₀.treeNT = U := (Finset.mem_filter.mp ht₀).2
      rcases goldstine_pump U hd t₀ ht₀U with ⟨t, _, ht_parikh⟩
      exact ⟨t.yield, t.yield_derives, ht_parikh⟩
  rw [hEq]
  refine IsSemilinearSet.biUnion_finset fun U _ => ?_
  refine IsSemilinearSet.biUnion_finset fun t₀ _ => ?_
  exact ((isLinearSet_iff_exists_image_closure _).mpr
    ⟨parikhVector t₀.yield, pumpPeriods g U, rfl⟩).isSemilinearSet

end GoldstineMain

end ChomskyNormalFormGrammar
