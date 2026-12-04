module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
@[expose]
public section

/-! # `Linear ⊆ Ultralinear`

Every linear language has ultralinear rank `0`, hence is ultralinear.
-/

variable {T : Type}

/-- Linear languages form a subclass of ultralinear languages. -/
public theorem Linear_subclass_Ultralinear :
    (Linear : Set (Language T)) ⊆ (Ultralinear : Set (Language T)) :=
  fun _ hL => is_Linear_imp_is_Ultralinear hL

/-- Rank-`k` ultralinear languages form a subclass of `Ultralinear`. -/
public theorem UltralinearRank_subclass_Ultralinear (k : ℕ) :
    (UltralinearRank k : Set (Language T)) ⊆ (Ultralinear : Set (Language T)) :=
  fun _ ⟨g, hg, hlang⟩ => ⟨g, ⟨k, hg⟩, hlang⟩

/-- Monotonicity of `UltralinearRank` in the rank bound `k`. -/
public theorem UltralinearRank_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (UltralinearRank k₁ : Set (Language T)) ⊆ (UltralinearRank k₂ : Set (Language T)) :=
  fun _ hL => is_Ultralinear_rank_mono hle hL

end
