module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.FiniteState.Definition
public import Langlib.Classes.Regular.Definition
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.List.TFAE
public import Mathlib.SetTheory.Cardinal.Finite
import Langlib.Automata.FiniteState.Equivalence.Regular
@[expose]
public section

/-!
# Myhill–Nerode Theorem and DFA Minimization

This file develops the classical congruence-based Myhill–Nerode theorem, minimal deterministic
finite automata, quotient minimization, state-count optimality, and uniqueness of minimal DFAs
up to unique isomorphism.

## Main definitions

* `Language.NerodeEquiv L` — the Nerode right-congruence `x ≈ y ↔ ∀ z, x ++ z ∈ L ↔ y ++ z ∈ L`.
* `Language.quotientNerodeEquivEquivRangeLeftQuotient L` — canonical bijection between Nerode
  equivalence classes and left quotients `Set.range L.leftQuotient`.
* `IsRightInvariantSetoid` / `RespectsLanguage` — right-invariant equivalence relations on words
  refining membership in `L`.
* `DFA.Accessible`, `DFA.Distinguishable`, `DFA.Reduced`, `DFA.IsMinimal` — reachability,
  distinguishability, observability, and minimality of DFAs.
* `DFA.Iso M₁ M₂` — isomorphism of DFAs wrapping a state bijection preserving `start`, `step`,
  and `accept`.
* `DFA.minimize M` — explicit quotient minimization of `M` by restricting to reachable states and
  identifying states with identical future acceptance languages.

## Main results

* `Language.myhill_nerode_tfae` — 3-way equivalence between `L.IsRegular`, finiteness of the Nerode
  quotient, and existence of a finite-index right-invariant setoid respecting `L` (along with
  `is_DFA` and `[Fintype T]` `is_RG` characterizations).
* `Language.toDFA_isMinimal` — the Brzozowski/Myhill–Nerode canonical left-quotient DFA is minimal.
* `DFA.card_range_leftQuotient_le` / `DFA.card_range_leftQuotient_eq_iff_isMinimal` — every finite
  DFA for `L` has at least `Nat.card (Set.range L.leftQuotient)` states, with equality if and only
  if it is minimal (accessible and reduced).
* `DFA.accepts_minimize`, `DFA.minimize_isMinimal`, `DFA.card_minState_le` — correctness,
  minimality, and state-count bound for `M.minimize`.
* `DFA.IsMinimal.uniqueIso` — any two minimal DFAs accepting the same language are isomorphic via
  a unique `DFA.Iso`.
-/

universe u v v₁ v₂ v₃

/-! ## Section 1: Nerode Congruence & General Myhill–Nerode Theorem -/

section Nerode

variable {T : Type u}

namespace Language

/-- The Nerode right-congruence of a language `L`: two words `x` and `y` are equivalent when they
have the same set of accepting suffixes (`∀ z, x ++ z ∈ L ↔ y ++ z ∈ L`). -/
public def NerodeEquiv (L : Language T) : Setoid (List T) where
  r x y := ∀ z : List T, x ++ z ∈ L ↔ y ++ z ∈ L
  iseqv := {
    refl := fun _ _ => Iff.rfl
    symm := fun h z => (h z).symm
    trans := fun h₁ h₂ z => (h₁ z).trans (h₂ z)
  }

@[simp]
public theorem nerodeEquiv_iff {L : Language T} {x y : List T} :
    (L.NerodeEquiv).r x y ↔ ∀ z : List T, x ++ z ∈ L ↔ y ++ z ∈ L :=
  Iff.rfl

/-- Two words are Nerode-equivalent if and only if they determine the same left quotient of `L`. -/
public theorem nerodeEquiv_iff_leftQuotient_eq {L : Language T} {x y : List T} :
    (L.NerodeEquiv).r x y ↔ L.leftQuotient x = L.leftQuotient y := by
  constructor
  · intro h
    ext z
    exact h z
  · intro h z
    change z ∈ L.leftQuotient x ↔ z ∈ L.leftQuotient y
    rw [h]

/-- The Nerode equivalence relation is right-invariant under arbitrary word concatenation. -/
public theorem nerodeEquiv_append_right {L : Language T} {x y : List T}
    (h : (L.NerodeEquiv).r x y) (w : List T) :
    (L.NerodeEquiv).r (x ++ w) (y ++ w) := by
  intro z
  simpa only [List.append_assoc] using h (w ++ z)

/-- Canonical equivalence between the quotient by `L.NerodeEquiv` and the range of left quotients
`Set.range L.leftQuotient`. -/
public noncomputable def quotientNerodeEquivEquivRangeLeftQuotient (L : Language T) :
    Quotient (L.NerodeEquiv) ≃ Set.range L.leftQuotient where
  toFun := Quotient.lift (Set.rangeFactorization L.leftQuotient) fun _ _ h =>
    Subtype.ext (nerodeEquiv_iff_leftQuotient_eq.mp h)
  invFun s := Quotient.mk (L.NerodeEquiv) s.2.choose
  left_inv := Quotient.ind fun x =>
    Quotient.sound (nerodeEquiv_iff_leftQuotient_eq.mpr
      (Exists.choose_spec (⟨x, rfl⟩ : L.leftQuotient x ∈ Set.range L.leftQuotient)))
  right_inv s := Subtype.ext s.2.choose_spec

@[simp]
public theorem quotientNerodeEquivEquivRangeLeftQuotient_mk (L : Language T) (x : List T) :
    L.quotientNerodeEquivEquivRangeLeftQuotient (Quotient.mk (L.NerodeEquiv) x) =
      ⟨L.leftQuotient x, ⟨x, rfl⟩⟩ :=
  rfl

@[simp]
public theorem quotientNerodeEquivEquivRangeLeftQuotient_mk_val (L : Language T) (x : List T) :
    (L.quotientNerodeEquivEquivRangeLeftQuotient (Quotient.mk (L.NerodeEquiv) x)).val =
      L.leftQuotient x :=
  rfl

public theorem card_quotient_nerodeEquiv (L : Language T) :
    Nat.card (Quotient (L.NerodeEquiv)) = Nat.card (Set.range L.leftQuotient) :=
  Nat.card_congr L.quotientNerodeEquivEquivRangeLeftQuotient

end Language

/-- A setoid on `List T` is right-invariant if equivalence is preserved under appending single
letters on the right. -/
public def IsRightInvariantSetoid (r : Setoid (List T)) : Prop :=
  ∀ ⦃x y : List T⦄, r.r x y → ∀ a : T, r.r (x ++ [a]) (y ++ [a])

/-- A right-invariant setoid is preserved under appending arbitrary words on the right. -/
public theorem IsRightInvariantSetoid.append_right {r : Setoid (List T)}
    (hr : IsRightInvariantSetoid r) {x y : List T} (hxy : r.r x y) (w : List T) :
    r.r (x ++ w) (y ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton w a ih =>
    simpa only [List.append_assoc] using hr ih a

/-- A setoid on `List T` respects (saturates) a language `L` if equivalent words agree on
membership in `L`. -/
public def RespectsLanguage (r : Setoid (List T)) (L : Language T) : Prop :=
  ∀ ⦃x y : List T⦄, r.r x y → (x ∈ L ↔ y ∈ L)

/-- Every right-invariant setoid respecting `L` refines `L.NerodeEquiv` (`L.NerodeEquiv` is the
coarsest such setoid). -/
public theorem IsRightInvariantSetoid.le_nerodeEquiv {r : Setoid (List T)} {L : Language T}
    (hr : IsRightInvariantSetoid r) (hL : RespectsLanguage r L) :
    r ≤ L.NerodeEquiv := by
  intro x y hxy z
  exact hL (hr.append_right hxy z)

namespace Language

public theorem isRightInvariantSetoid_nerodeEquiv (L : Language T) :
    IsRightInvariantSetoid (L.NerodeEquiv) :=
  fun _ _ h a => nerodeEquiv_append_right h [a]

public theorem respectsLanguage_nerodeEquiv (L : Language T) :
    RespectsLanguage (L.NerodeEquiv) L := by
  intro x y h
  simpa using h []

/-- `L` is regular if and only if its Nerode quotient is finite. -/
public theorem isRegular_iff_finite_quotient_nerodeEquiv {L : Language T} :
    L.IsRegular ↔ Finite (Quotient (L.NerodeEquiv)) := by
  rw [isRegular_iff_finite_range_leftQuotient, ← Set.finite_coe_iff,
    L.quotientNerodeEquivEquivRangeLeftQuotient.finite_iff]

/-- The Nerode quotient of `L` is finite if and only if there exists some finite-index
right-invariant setoid on words that respects `L`. -/
public theorem finite_quotient_nerodeEquiv_iff_exists_rightInvariantSetoid {L : Language T} :
    Finite (Quotient (L.NerodeEquiv)) ↔
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧
        Finite (Quotient r) := by
  constructor
  · intro hfin
    exact ⟨L.NerodeEquiv, L.isRightInvariantSetoid_nerodeEquiv,
      L.respectsLanguage_nerodeEquiv, hfin⟩
  · rintro ⟨r, hr, hL, hfin⟩
    let proj : Quotient r → Quotient (L.NerodeEquiv) :=
      Quotient.lift (Quotient.mk (L.NerodeEquiv)) fun _ _ h =>
        Quotient.sound (hr.le_nerodeEquiv hL h)
    have hsurj : Function.Surjective proj :=
      Quotient.ind fun x => ⟨Quotient.mk r x, rfl⟩
    exact Finite.of_surjective proj hsurj

/-- `L` is regular if and only if there exists a finite-index right-invariant setoid respecting
`L`. -/
public theorem isRegular_iff_exists_rightInvariantSetoid {L : Language T} :
    L.IsRegular ↔
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧
        Finite (Quotient r) :=
  isRegular_iff_finite_quotient_nerodeEquiv.trans
    finite_quotient_nerodeEquiv_iff_exists_rightInvariantSetoid

/-- **General 3-way Myhill–Nerode Theorem**: a language is regular iff its Nerode congruence has
finitely many classes iff it is saturated by a right-invariant equivalence relation of finite
index. -/
public theorem myhill_nerode_tfae (L : Language T) :
    List.TFAE [
      L.IsRegular,
      Finite (Quotient (L.NerodeEquiv)),
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧ Finite (Quotient r)
    ] :=
  List.tfae_cons_cons.mpr ⟨isRegular_iff_finite_quotient_nerodeEquiv,
    List.tfae_cons_cons.mpr ⟨finite_quotient_nerodeEquiv_iff_exists_rightInvariantSetoid,
      List.tfae_singleton _⟩⟩

end Language

end Nerode

section LanglibMyhillNerode

variable {T : Type}

/-- `is_DFA` agrees definitionally with Mathlib's `Language.IsRegular`. -/
public theorem is_DFA_iff_isRegular {L : Language T} : is_DFA L ↔ L.IsRegular :=
  Iff.rfl

public theorem is_DFA_iff_finite_range_leftQuotient {L : Language T} :
    is_DFA L ↔ (Set.range L.leftQuotient).Finite :=
  Language.isRegular_iff_finite_range_leftQuotient

public theorem is_DFA_iff_finite_quotient_nerodeEquiv {L : Language T} :
    is_DFA L ↔ Finite (Quotient (L.NerodeEquiv)) :=
  Language.isRegular_iff_finite_quotient_nerodeEquiv

public theorem is_DFA_iff_exists_rightInvariantSetoid {L : Language T} :
    is_DFA L ↔
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧
        Finite (Quotient r) :=
  Language.isRegular_iff_exists_rightInvariantSetoid

/-- Myhill–Nerode TFAE for `is_DFA`. -/
public theorem myhill_nerode_dfa_tfae (L : Language T) :
    List.TFAE [
      is_DFA L,
      Finite (Quotient (L.NerodeEquiv)),
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧ Finite (Quotient r)
    ] :=
  Language.myhill_nerode_tfae L

section FiniteAlphabet

variable [Fintype T]

public theorem is_RG_iff_is_DFA {L : Language T} : is_RG L ↔ is_DFA L :=
  is_RG_iff_isRegular

public theorem is_RG_iff_finite_range_leftQuotient {L : Language T} :
    is_RG L ↔ (Set.range L.leftQuotient).Finite :=
  is_RG_iff_isRegular.trans Language.isRegular_iff_finite_range_leftQuotient

public theorem is_RG_iff_finite_quotient_nerodeEquiv {L : Language T} :
    is_RG L ↔ Finite (Quotient (L.NerodeEquiv)) :=
  is_RG_iff_isRegular.trans Language.isRegular_iff_finite_quotient_nerodeEquiv

public theorem is_RG_iff_exists_rightInvariantSetoid {L : Language T} :
    is_RG L ↔
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧
        Finite (Quotient r) :=
  is_RG_iff_isRegular.trans Language.isRegular_iff_exists_rightInvariantSetoid

/-- Myhill–Nerode 3-way TFAE for `is_RG` over a finite alphabet. -/
public theorem myhill_nerode_rg_tfae (L : Language T) :
    List.TFAE [
      is_RG L,
      Finite (Quotient (L.NerodeEquiv)),
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧ Finite (Quotient r)
    ] :=
  List.tfae_cons_cons.mpr ⟨is_RG_iff_finite_quotient_nerodeEquiv,
    List.tfae_cons_cons.mpr
      ⟨Language.finite_quotient_nerodeEquiv_iff_exists_rightInvariantSetoid,
        List.tfae_singleton _⟩⟩

/-- Combined Myhill–Nerode TFAE across `is_RG`, `is_DFA`, `Language.IsRegular`, Nerode quotients,
and right-invariant setoids over a finite alphabet. -/
public theorem myhill_nerode_rg_dfa_tfae (L : Language T) :
    List.TFAE [
      is_RG L,
      is_DFA L,
      L.IsRegular,
      Finite (Quotient (L.NerodeEquiv)),
      ∃ r : Setoid (List T), IsRightInvariantSetoid r ∧ RespectsLanguage r L ∧ Finite (Quotient r)
    ] :=
  List.tfae_cons_cons.mpr ⟨is_RG_iff_is_DFA,
    List.tfae_cons_cons.mpr ⟨is_DFA_iff_isRegular, Language.myhill_nerode_tfae L⟩⟩

end FiniteAlphabet

end LanglibMyhillNerode

/-! ## Section 2: DFA Minimization & Uniqueness up to Unique Isomorphism -/

section Minimization

variable {T : Type u} {σ : Type v} {σ₁ : Type v₁} {σ₂ : Type v₂} {σ₃ : Type v₃}

namespace DFA

/-- A DFA is accessible (connected) if every state is reachable from `M.start` by some input
word. -/
public def Accessible (M : DFA T σ) : Prop :=
  Function.Surjective M.eval

/-- Two states of a DFA are distinguishable if their accepted future languages differ. -/
public def Distinguishable (M : DFA T σ) (q₁ q₂ : σ) : Prop :=
  M.acceptsFrom q₁ ≠ M.acceptsFrom q₂

public theorem distinguishable_iff_exists (M : DFA T σ) (q₁ q₂ : σ) :
    M.Distinguishable q₁ q₂ ↔
      ∃ w : List T, (w ∈ M.acceptsFrom q₁ ↔ w ∉ M.acceptsFrom q₂) := by
  classical
  constructor
  · intro h
    have hnot : ¬ ∀ w : List T, w ∈ M.acceptsFrom q₁ ↔ w ∈ M.acceptsFrom q₂ :=
      fun hall => h (Set.ext hall)
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    exact ⟨w, by tauto⟩
  · rintro ⟨w, hw⟩ heq
    rw [heq] at hw
    exact hw.mp (by tauto) (hw.mpr (fun h => hw.mp h h))

/-- A DFA is reduced (observable) if distinct states have distinct future acceptance languages. -/
public def Reduced (M : DFA T σ) : Prop :=
  Function.Injective M.acceptsFrom

public theorem reduced_iff_forall_ne_distinguishable (M : DFA T σ) :
    M.Reduced ↔ ∀ ⦃q₁ q₂ : σ⦄, q₁ ≠ q₂ → M.Distinguishable q₁ q₂ := by
  simp only [Reduced, Function.Injective, Distinguishable]
  exact ⟨fun h _ _ hne heq => hne (h heq), fun h _ _ heq => by_contra fun hne => h hne heq⟩

/-- A DFA is minimal if it is both accessible and reduced. -/
public def IsMinimal (M : DFA T σ) : Prop :=
  M.Accessible ∧ M.Reduced

public theorem acceptsFrom_step (M : DFA T σ) (q : σ) (a : T) :
    M.acceptsFrom (M.step q a) = (M.acceptsFrom q).leftQuotient [a] := by
  ext w
  simp [mem_acceptsFrom, Language.mem_leftQuotient]

public theorem nil_mem_acceptsFrom_iff (M : DFA T σ) (q : σ) :
    [] ∈ M.acceptsFrom q ↔ q ∈ M.accept :=
  Iff.rfl

/-- An isomorphism between two DFAs over the same alphabet, consisting of a state equivalence
preserving the start state, transitions, and accepting states. -/
@[ext]
public structure Iso (M₁ : DFA T σ₁) (M₂ : DFA T σ₂) where
  /-- Underlying state bijection. -/
  equiv : σ₁ ≃ σ₂
  /-- Preservation of the initial state. -/
  map_start : equiv M₁.start = M₂.start
  /-- Equivariance under transitions. -/
  map_step : ∀ (q : σ₁) (a : T), equiv (M₁.step q a) = M₂.step (equiv q) a
  /-- Exact preservation of accepting states. -/
  map_accept : ∀ (q : σ₁), equiv q ∈ M₂.accept ↔ q ∈ M₁.accept

namespace Iso

/-- Identity isomorphism of a DFA. -/
public def refl (M : DFA T σ) : Iso M M where
  equiv := Equiv.refl σ
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := Iff.rfl

/-- Inverse of a DFA isomorphism. -/
public def symm {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) : Iso M₂ M₁ where
  equiv := e.equiv.symm
  map_start := e.equiv.symm_apply_eq.mpr e.map_start.symm
  map_step q a := e.equiv.symm_apply_eq.mpr <| by
    simpa [e.equiv.apply_symm_apply] using (e.map_step (e.equiv.symm q) a).symm
  map_accept q := by
    simpa [e.equiv.apply_symm_apply] using (e.map_accept (e.equiv.symm q)).symm

/-- Composition of DFA isomorphisms. -/
public def trans {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} {M₃ : DFA T σ₃}
    (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : Iso M₁ M₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_start := by simp [e₁.map_start, e₂.map_start]
  map_step q a := by simp [e₁.map_step, e₂.map_step]
  map_accept q := (e₂.map_accept (e₁.equiv q)).trans (e₁.map_accept q)

/-- `M.reindex g` is canonically isomorphic to `M`. -/
public def ofReindex (M : DFA T σ₁) (g : σ₁ ≃ σ₂) : Iso M (M.reindex g) where
  equiv := g
  map_start := rfl
  map_step q a := by simp
  map_accept q := by simp

@[simp]
public theorem map_evalFrom {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂)
    (q : σ₁) (w : List T) :
    e.equiv (M₁.evalFrom q w) = M₂.evalFrom (e.equiv q) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    simp [evalFrom_append_singleton, ih, e.map_step]

@[simp]
public theorem map_eval {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) (w : List T) :
    e.equiv (M₁.eval w) = M₂.eval w := by
  simp [eval, e.map_evalFrom, e.map_start]

@[simp]
public theorem acceptsFrom_equiv {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) (q : σ₁) :
    M₂.acceptsFrom (e.equiv q) = M₁.acceptsFrom q := by
  ext w
  rw [mem_acceptsFrom, mem_acceptsFrom, ← e.map_evalFrom, e.map_accept]

public theorem accepts_eq {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) :
    M₁.accepts = M₂.accepts := by
  rw [accepts, accepts, ← e.map_start, e.acceptsFrom_equiv]

public theorem accessible_iff {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) :
    M₁.Accessible ↔ M₂.Accessible := by
  constructor
  · intro h₁ q₂
    obtain ⟨w, hw⟩ := h₁ (e.equiv.symm q₂)
    exact ⟨w, by rw [← e.map_eval, hw, e.equiv.apply_symm_apply]⟩
  · intro h₂ q₁
    obtain ⟨w, hw⟩ := h₂ (e.equiv q₁)
    exact ⟨w, e.equiv.injective (by rw [e.map_eval, hw])⟩

public theorem reduced_iff {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) :
    M₁.Reduced ↔ M₂.Reduced := by
  constructor
  · intro h₁ q₁ q₂ h
    apply e.equiv.symm.injective
    apply h₁
    have h₁' := e.symm.acceptsFrom_equiv q₁
    have h₂' := e.symm.acceptsFrom_equiv q₂
    change M₁.acceptsFrom (e.equiv.symm q₁) = M₂.acceptsFrom q₁ at h₁'
    change M₁.acceptsFrom (e.equiv.symm q₂) = M₂.acceptsFrom q₂ at h₂'
    rw [h₁', h₂', h]
  · intro h₂ q₁ q₂ h
    apply e.equiv.injective
    apply h₂
    rw [e.acceptsFrom_equiv, e.acceptsFrom_equiv, h]

public theorem isMinimal_iff {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (e : Iso M₁ M₂) :
    M₁.IsMinimal ↔ M₂.IsMinimal :=
  and_congr e.accessible_iff e.reduced_iff

/-- Between an accessible domain DFA and any target DFA, at most one isomorphism can exist. -/
public theorem subsingleton_of_accessible {M₁ : DFA T σ₁} {M₂ : DFA T σ₂}
    (h₁ : M₁.Accessible) : Subsingleton (Iso M₁ M₂) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  ext q
  obtain ⟨w, rfl⟩ := h₁ q
  rw [e₁.map_eval, e₂.map_eval]

end Iso

end DFA

/-! ### Minimality of Mathlib's Canonical Left-Quotient DFA `Language.toDFA` -/

namespace Language

@[simp]
public theorem evalFrom_toDFA_val (L : Language T) (s : Set.range L.leftQuotient) (w : List T) :
    (L.toDFA.evalFrom s w).val = s.val.leftQuotient w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    simp [DFA.evalFrom_append_singleton, ih, leftQuotient_append]

@[simp]
public theorem eval_toDFA_val (L : Language T) (w : List T) :
    (L.toDFA.eval w).val = L.leftQuotient w := by
  simp [DFA.eval]

@[simp]
public theorem acceptsFrom_toDFA (L : Language T) (s : Set.range L.leftQuotient) :
    L.toDFA.acceptsFrom s = s.val := by
  ext w
  simp [DFA.mem_acceptsFrom, evalFrom_toDFA_val, mem_leftQuotient]

public theorem toDFA_accessible (L : Language T) : L.toDFA.Accessible := by
  rintro ⟨_, w, rfl⟩
  exact ⟨w, Subtype.ext (eval_toDFA_val L w)⟩

public theorem toDFA_reduced (L : Language T) : L.toDFA.Reduced := by
  intro s₁ s₂ h
  apply Subtype.ext
  simpa only [acceptsFrom_toDFA] using h

/-- Mathlib's canonical left-quotient automaton `L.toDFA` is minimal (accessible and reduced). -/
public theorem toDFA_isMinimal (L : Language T) : L.toDFA.IsMinimal :=
  ⟨toDFA_accessible L, toDFA_reduced L⟩

end Language

/-! ### Uniqueness of Minimal DFAs up to Unique Isomorphism -/

namespace DFA.IsMinimal

/-- Any two isomorphisms out of a minimal DFA are equal. -/
public theorem subsingleton_iso {M₁ : DFA T σ₁} {M₂ : DFA T σ₂} (h₁ : M₁.IsMinimal) :
    Subsingleton (DFA.Iso M₁ M₂) :=
  DFA.Iso.subsingleton_of_accessible h₁.1

/-- Canonical isomorphism between any two minimal DFAs accepting the same language. -/
public noncomputable def iso {M₁ : DFA T σ₁} {M₂ : DFA T σ₂}
    (h₁ : M₁.IsMinimal) (h₂ : M₂.IsMinimal) (hL : M₁.accepts = M₂.accepts) :
    DFA.Iso M₁ M₂ := by
  have heval : ∀ w : List T, M₁.acceptsFrom (M₁.eval w) = M₂.acceptsFrom (M₂.eval w) := by
    intro w
    rw [← Language.leftQuotient_accepts_apply, ← Language.leftQuotient_accepts_apply, hL]
  let toFun : σ₁ → σ₂ := fun q₁ => M₂.eval (h₁.1 q₁).choose
  let invFun : σ₂ → σ₁ := fun q₂ => M₁.eval (h₂.1 q₂).choose
  have hto : ∀ q₁ : σ₁, M₂.acceptsFrom (toFun q₁) = M₁.acceptsFrom q₁ := by
    intro q₁
    dsimp only [toFun]
    rw [← heval, (h₁.1 q₁).choose_spec]
  have hinv : ∀ q₂ : σ₂, M₁.acceptsFrom (invFun q₂) = M₂.acceptsFrom q₂ := by
    intro q₂
    dsimp only [invFun]
    rw [heval, (h₂.1 q₂).choose_spec]
  refine {
    equiv := {
      toFun := toFun
      invFun := invFun
      left_inv := fun q₁ => h₁.2 (by rw [hinv, hto])
      right_inv := fun q₂ => h₂.2 (by rw [hto, hinv])
    }
    map_start := h₂.2 (by
      change M₂.acceptsFrom (toFun M₁.start) = M₂.acceptsFrom M₂.start
      rw [hto]
      exact hL)
    map_step := fun q₁ a => h₂.2 (by
      change M₂.acceptsFrom (toFun (M₁.step q₁ a)) = M₂.acceptsFrom (M₂.step (toFun q₁) a)
      rw [hto, M₁.acceptsFrom_step, M₂.acceptsFrom_step, hto])
    map_accept := fun q₁ => by
      change toFun q₁ ∈ M₂.accept ↔ q₁ ∈ M₁.accept
      rw [← M₂.nil_mem_acceptsFrom_iff, ← M₁.nil_mem_acceptsFrom_iff, hto]
  }

/-- Two minimal DFAs accepting the same language are isomorphic. -/
public theorem nonempty_iso {M₁ : DFA T σ₁} {M₂ : DFA T σ₂}
    (h₁ : M₁.IsMinimal) (h₂ : M₂.IsMinimal) (hL : M₁.accepts = M₂.accepts) :
    Nonempty (DFA.Iso M₁ M₂) :=
  ⟨h₁.iso h₂ hL⟩

/-- **Uniqueness of Minimal DFA up to Unique Isomorphism**: between any two minimal DFAs accepting
the same language, there exists a unique DFA isomorphism. -/
@[instance_reducible]
public noncomputable def uniqueIso {M₁ : DFA T σ₁} {M₂ : DFA T σ₂}
    (h₁ : M₁.IsMinimal) (h₂ : M₂.IsMinimal) (hL : M₁.accepts = M₂.accepts) :
    Unique (DFA.Iso M₁ M₂) where
  default := h₁.iso h₂ hL
  uniq e := (h₁.subsingleton_iso).elim e _

/-- Every minimal DFA `M` is uniquely isomorphic to the canonical left-quotient DFA of `M.accepts`. -/
public noncomputable def isoToDFA {M : DFA T σ} (hM : M.IsMinimal) :
    DFA.Iso M M.accepts.toDFA :=
  hM.iso (Language.toDFA_isMinimal M.accepts) (Language.accepts_toDFA M.accepts).symm

/-- Every minimal DFA accepting `L` has the exact same state cardinality as `Set.range L.leftQuotient`. -/
public theorem card_eq_card_range_leftQuotient {M : DFA T σ} {L : Language T}
    (hM : M.IsMinimal) (hL : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) = Nat.card σ := by
  subst hL
  exact Nat.card_congr hM.isoToDFA.equiv.symm

end DFA.IsMinimal

/-! ### State-Count Optimality -/

namespace DFA

/-- Canonical injection from left quotients of `L = M.accepts` into states of `M` by choosing a
representative word for each left quotient and evaluating `M`. -/
private noncomputable def leftQuotientToState (M : DFA T σ) {L : Language T}
    (_hL : M.accepts = L) (s : Set.range L.leftQuotient) : σ :=
  M.eval s.2.choose

private theorem acceptsFrom_leftQuotientToState (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) (s : Set.range L.leftQuotient) :
    M.acceptsFrom (M.leftQuotientToState hL s) = s.val := by
  dsimp only [leftQuotientToState]
  rw [← Language.leftQuotient_accepts_apply, hL, s.2.choose_spec]

private theorem leftQuotientToState_injective (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) :
    Function.Injective (M.leftQuotientToState hL) := by
  intro s₁ s₂ h
  apply Subtype.ext
  rw [← M.acceptsFrom_leftQuotientToState hL s₁, ← M.acceptsFrom_leftQuotientToState hL s₂, h]

/-- **State-Count Optimality (`[Finite σ]`)**: every finite-state DFA recognizing `L` has at least
`Nat.card (Set.range L.leftQuotient)` states. -/
public theorem card_range_leftQuotient_le [Finite σ] (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) ≤ Nat.card σ :=
  Nat.card_le_card_of_injective (M.leftQuotientToState hL) (M.leftQuotientToState_injective hL)

public theorem card_quotient_nerodeEquiv_le [Finite σ] (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) :
    Nat.card (Quotient (L.NerodeEquiv)) ≤ Nat.card σ := by
  rw [L.card_quotient_nerodeEquiv]
  exact M.card_range_leftQuotient_le hL

/-- **State-Count Optimality (`[Fintype σ]`)**: every `Fintype` DFA recognizing `L` has at least
`Nat.card (Set.range L.leftQuotient)` states. -/
public theorem card_range_leftQuotient_le_fintypeCard [Fintype σ] (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) ≤ Fintype.card σ := by
  rw [← Nat.card_eq_fintype_card]
  exact M.card_range_leftQuotient_le hL

/-- **State-Count Equality Characterization (`[Finite σ]`)**: a finite DFA recognizing `L` achieves
the lower bound `Nat.card (Set.range L.leftQuotient)` if and only if it is minimal (accessible and
reduced). -/
public theorem card_range_leftQuotient_eq_iff_isMinimal [Finite σ] (M : DFA T σ) {L : Language T}
    (hL : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) = Nat.card σ ↔ M.IsMinimal := by
  constructor
  · intro hcard
    have hbij : Function.Bijective (M.leftQuotientToState hL) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨M.leftQuotientToState_injective hL, hcard⟩
    refine ⟨?_, ?_⟩
    · intro q
      obtain ⟨s, rfl⟩ := hbij.2 q
      exact ⟨s.2.choose, rfl⟩
    · intro q₁ q₂ hacc
      obtain ⟨s₁, rfl⟩ := hbij.2 q₁
      obtain ⟨s₂, rfl⟩ := hbij.2 q₂
      have hs : s₁ = s₂ := Subtype.ext <| by
        simpa only [M.acceptsFrom_leftQuotientToState hL] using hacc
      rw [hs]
  · intro hmin
    exact hmin.card_eq_card_range_leftQuotient hL

/-- **State-Count Equality Characterization (`[Fintype σ]`)**: a `Fintype` DFA recognizing `L` has
`Fintype.card σ = Nat.card (Set.range L.leftQuotient)` if and only if it is minimal. -/
public theorem card_range_leftQuotient_eq_fintypeCard_iff_isMinimal [Fintype σ] (M : DFA T σ)
    {L : Language T} (hL : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) = Fintype.card σ ↔ M.IsMinimal := by
  rw [← Nat.card_eq_fintype_card]
  exact M.card_range_leftQuotient_eq_iff_isMinimal hL

/-! ### Explicit Quotient Minimization `DFA.minimize` -/

/-- The subtype of states of `M` reachable from `M.start`. -/
public abbrev ReachableState (M : DFA T σ) : Type v :=
  { q : σ // ∃ w : List T, M.eval w = q }

/-- Restriction of a DFA `M` to its reachable states `M.ReachableState`. -/
public def restrictReachable (M : DFA T σ) : DFA T M.ReachableState where
  step q a := ⟨M.step q.val a, let ⟨w, hw⟩ := q.2; ⟨w ++ [a], by simp [hw]⟩⟩
  start := ⟨M.start, ⟨[], rfl⟩⟩
  accept := { q | q.val ∈ M.accept }

@[simp]
public theorem evalFrom_restrictReachable_val (M : DFA T σ) (q : M.ReachableState) (w : List T) :
    (M.restrictReachable.evalFrom q w).val = M.evalFrom q.val w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [evalFrom_append_singleton, evalFrom_append_singleton]
    change M.step (M.restrictReachable.evalFrom q w).val a = M.step (M.evalFrom q.val w) a
    rw [ih]

@[simp]
public theorem eval_restrictReachable_val (M : DFA T σ) (w : List T) :
    (M.restrictReachable.eval w).val = M.eval w :=
  evalFrom_restrictReachable_val M M.restrictReachable.start w

@[simp]
public theorem acceptsFrom_restrictReachable (M : DFA T σ) (q : M.ReachableState) :
    M.restrictReachable.acceptsFrom q = M.acceptsFrom q.val := by
  ext w
  rw [mem_acceptsFrom, mem_acceptsFrom]
  change (M.restrictReachable.evalFrom q w).val ∈ M.accept ↔ M.evalFrom q.val w ∈ M.accept
  rw [evalFrom_restrictReachable_val]

@[simp]
public theorem accepts_restrictReachable (M : DFA T σ) :
    M.restrictReachable.accepts = M.accepts :=
  acceptsFrom_restrictReachable M M.restrictReachable.start

public theorem restrictReachable_accessible (M : DFA T σ) :
    M.restrictReachable.Accessible := by
  rintro ⟨q, w, hw⟩
  exact ⟨w, Subtype.ext (by simp [hw])⟩

/-- Indistinguishability equivalence relation on reachable states of `M`: two reachable states are
equivalent if `M.acceptsFrom` agrees on them. -/
public def IndistinguishableSetoid (M : DFA T σ) : Setoid M.ReachableState where
  r q₁ q₂ := M.acceptsFrom q₁.val = M.acceptsFrom q₂.val
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂
  }

/-- State type of the minimized DFA `M.minimize`: reachable states modulo indistinguishability. -/
public abbrev MinState (M : DFA T σ) : Type v :=
  Quotient M.IndistinguishableSetoid

/-- Explicit quotient minimization of a DFA `M`, obtained by restricting to reachable states and
quotienting by `M.acceptsFrom q₁ = M.acceptsFrom q₂`. -/
public def minimize (M : DFA T σ) : DFA T M.MinState where
  step s a :=
    Quotient.liftOn s
      (fun q => Quotient.mk M.IndistinguishableSetoid (M.restrictReachable.step q a))
      fun q₁ q₂ (h : M.acceptsFrom q₁.val = M.acceptsFrom q₂.val) =>
        Quotient.sound <| by
          change M.acceptsFrom (M.step q₁.val a) = M.acceptsFrom (M.step q₂.val a)
          rw [M.acceptsFrom_step, M.acceptsFrom_step, h]
  start := Quotient.mk M.IndistinguishableSetoid M.restrictReachable.start
  accept := { s |
    Quotient.liftOn s (fun q => q.val ∈ M.accept)
      fun q₁ q₂ (h : M.acceptsFrom q₁.val = M.acceptsFrom q₂.val) =>
        propext <| by
          rw [← M.nil_mem_acceptsFrom_iff, ← M.nil_mem_acceptsFrom_iff, h] }

@[simp]
public theorem evalFrom_minimize_mk (M : DFA T σ) (q : M.ReachableState) (w : List T) :
    M.minimize.evalFrom (Quotient.mk M.IndistinguishableSetoid q) w =
      Quotient.mk M.IndistinguishableSetoid (M.restrictReachable.evalFrom q w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [evalFrom_append_singleton, evalFrom_append_singleton, ih]
    rfl

@[simp]
public theorem eval_minimize (M : DFA T σ) (w : List T) :
    M.minimize.eval w =
      Quotient.mk M.IndistinguishableSetoid (M.restrictReachable.eval w) :=
  evalFrom_minimize_mk M M.restrictReachable.start w

@[simp]
public theorem acceptsFrom_minimize_mk (M : DFA T σ) (q : M.ReachableState) :
    M.minimize.acceptsFrom (Quotient.mk M.IndistinguishableSetoid q) =
      M.acceptsFrom q.val := by
  ext w
  rw [mem_acceptsFrom, mem_acceptsFrom, evalFrom_minimize_mk]
  change (M.restrictReachable.evalFrom q w).val ∈ M.accept ↔ M.evalFrom q.val w ∈ M.accept
  rw [evalFrom_restrictReachable_val]

/-- `M.minimize` accepts the exact same language as `M`. -/
@[simp]
public theorem accepts_minimize (M : DFA T σ) : M.minimize.accepts = M.accepts :=
  acceptsFrom_minimize_mk M M.restrictReachable.start

public theorem minimize_accessible (M : DFA T σ) : M.minimize.Accessible := by
  refine Quotient.ind fun q => ?_
  obtain ⟨w, hw⟩ := M.restrictReachable_accessible q
  exact ⟨w, by rw [eval_minimize, hw]⟩

public theorem minimize_reduced (M : DFA T σ) : M.minimize.Reduced := by
  refine Quotient.ind₂ fun q₁ q₂ h => Quotient.sound ?_
  change M.acceptsFrom q₁.val = M.acceptsFrom q₂.val
  simpa only [acceptsFrom_minimize_mk] using h

/-- `M.minimize` is minimal (accessible and reduced). -/
public theorem minimize_isMinimal (M : DFA T σ) : M.minimize.IsMinimal :=
  ⟨M.minimize_accessible, M.minimize_reduced⟩

/-- Canonical isomorphism between `M.minimize` and Mathlib's `M.accepts.toDFA`. -/
public noncomputable def minimizeIsoToDFA (M : DFA T σ) :
    DFA.Iso M.minimize M.accepts.toDFA :=
  M.minimize_isMinimal.iso (Language.toDFA_isMinimal M.accepts)
    (M.accepts_minimize.trans (Language.accepts_toDFA M.accepts).symm)

public instance instFiniteReachableState [Finite σ] (M : DFA T σ) :
    Finite M.ReachableState :=
  Subtype.finite

public instance instFiniteMinState [Finite σ] (M : DFA T σ) :
    Finite M.MinState :=
  Quotient.finite M.IndistinguishableSetoid

/-- Noncomputable `Fintype` instance on `M.MinState` when `σ` is a `Fintype`. -/
public noncomputable instance instFintypeMinState [Fintype σ] (M : DFA T σ) :
    Fintype M.MinState :=
  Fintype.ofFinite M.MinState

public theorem card_minState_eq_card_range_leftQuotient (M : DFA T σ) :
    Nat.card M.MinState = Nat.card (Set.range M.accepts.leftQuotient) :=
  Nat.card_congr M.minimizeIsoToDFA.equiv

/-- Quotient minimization never increases the number of states (`[Finite σ]`). -/
public theorem card_minState_le [Finite σ] (M : DFA T σ) :
    Nat.card M.MinState ≤ Nat.card σ := by
  rw [M.card_minState_eq_card_range_leftQuotient]
  exact M.card_range_leftQuotient_le rfl

/-- Quotient minimization never increases `Fintype.card` (`[Fintype σ]`). -/
public theorem fintypeCard_minState_le [Fintype σ] (M : DFA T σ) :
    Fintype.card M.MinState ≤ Fintype.card σ := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact M.card_minState_le

public theorem card_minState_le_fintypeCard [Fintype σ] (M : DFA T σ) :
    Nat.card M.MinState ≤ Fintype.card σ := by
  rw [← Nat.card_eq_fintype_card]
  exact M.card_minState_le

end DFA

end Minimization
