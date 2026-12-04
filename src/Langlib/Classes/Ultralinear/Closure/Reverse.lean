module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
public import Langlib.Classes.RecursivelyEnumerable.Closure.Reverse
public import Langlib.Utilities.ClosurePredicates
@[expose]
public section

/-! # Ultralinear Languages Are Closed Under Reversal

`reversal_grammar g` reverses every rule's RHS while preserving `g.nt` and the set of
nonterminals appearing in each rule, so `grammar_ultralinear_rank k` is preserved for
every `k : ℕ`.
-/

variable {T : Type}

private lemma linear_output_reverse {N : Type} {s : List (symbol T N)}
    (hs : linear_output s) : linear_output s.reverse := by
  rcases hs with hterm | ⟨u, B, v, rfl⟩
  · left
    intro x hx
    exact hterm x (List.mem_reverse.mp hx)
  · right
    refine ⟨v.reverse, B, u.reverse, ?_⟩
    simp [List.reverse_append, List.append_assoc]

/-- `reversal_grammar` preserves `grammar_ultralinear_rank k`. -/
public theorem reversal_grammar_ultralinear_rank {k : ℕ} {g : grammar T}
    (hg : grammar_ultralinear_rank k g) :
    grammar_ultralinear_rank k (reversal_grammar g) := by
  obtain ⟨hcf, rank, hrules⟩ := hg
  refine ⟨?_, rank, ?_⟩
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hL, hR⟩ := hcf r₀ hr₀
    exact ⟨by change r₀.input_R.reverse = []; rw [hR]; rfl,
           by change r₀.input_L.reverse = []; rw [hL]; rfl⟩
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    rcases hrules r₀ hr₀ with ⟨hlin, hle⟩ | hlt
    · left
      refine ⟨linear_output_reverse hlin, ?_⟩
      intro B hB
      exact hle B (List.mem_reverse.mp hB)
    · right
      intro B hB
      exact hlt B (List.mem_reverse.mp hB)

/-- Rank-`k` ultralinear languages are closed under reversal. -/
public theorem is_Ultralinear_rank_reverse {k : ℕ} {L : Language T}
    (hL : is_Ultralinear_rank k L) :
    is_Ultralinear_rank k L.reverse := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨reversal_grammar g, reversal_grammar_ultralinear_rank hg,
    grammar_language_reversal_grammar g⟩

/-- Each fixed-rank slice `is_Ultralinear_rank k` is closed under reversal. -/
public theorem UltralinearRank_closedUnderReverse (k : ℕ) :
    ClosedUnderReverse (@is_Ultralinear_rank T k) :=
  fun _ hL => is_Ultralinear_rank_reverse hL

/-- Ultralinear languages are closed under reversal. -/
public theorem is_Ultralinear_reverse {L : Language T}
    (hL : is_Ultralinear L) : is_Ultralinear L.reverse := by
  obtain ⟨k, hk⟩ := is_Ultralinear_iff_exists_rank.mp hL
  exact is_Ultralinear_iff_exists_rank.mpr ⟨k, is_Ultralinear_rank_reverse hk⟩

/-- Reversal reflects ultralinearity. -/
@[simp]
public theorem is_Ultralinear_reverse_iff {L : Language T} :
    is_Ultralinear L.reverse ↔ is_Ultralinear L :=
  ⟨fun h => by simpa using is_Ultralinear_reverse h, is_Ultralinear_reverse⟩

/-- Ultralinear languages are closed under reversal (`ClosedUnderReverse`). -/
public theorem Ultralinear_closedUnderReverse : ClosedUnderReverse (@is_Ultralinear T) :=
  fun _ hL => is_Ultralinear_reverse hL

end
