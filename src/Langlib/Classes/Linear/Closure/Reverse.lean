module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Classes.RecursivelyEnumerable.Closure.Reverse
public import Langlib.Utilities.ClosurePredicates
@[expose]
public section

/-! # Linear languages are closed under reversal

Reversing every rule of a linear grammar (`reversal_grammar`) swaps and reverses the
terminal prefix and suffix around the at-most-one nonterminal, preserving `grammar_linear`.
Combined with `grammar_language_reversal_grammar`, this shows that `Linear` is closed under
language reversal.
-/

variable {T : Type}

/-- Reversing an unrestricted grammar preserves linearity. -/
public theorem reversal_grammar_linear {g : grammar T}
    (hg : grammar_linear g) : grammar_linear (reversal_grammar g) := by
  intro r hr
  change r ∈ List.map reversal_grule g.rules at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hL, hR, hout⟩ := hg r₀ hr₀
  refine ⟨?_, ?_, ?_⟩
  · change r₀.input_R.reverse = []
    rw [hR]
    rfl
  · change r₀.input_L.reverse = []
    rw [hL]
    rfl
  rcases hout with hpure | ⟨u, B, v, hout⟩
  · left
    intro s hs
    change s ∈ r₀.output_string.reverse at hs
    exact hpure s (List.mem_reverse.mp hs)
  · right
    refine ⟨v.reverse, B, u.reverse, ?_⟩
    simp only [reversal_grule, hout, List.reverse_append, List.reverse_singleton,
      List.map_reverse, List.append_assoc]
    rfl

/-- If `L` is linear, then its reversal `L.reverse` is linear. -/
public theorem is_Linear_reverse {L : Language T}
    (hL : is_Linear L) : is_Linear L.reverse := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨reversal_grammar g, reversal_grammar_linear hg,
    grammar_language_reversal_grammar g⟩

/-- Converse direction: if `L.reverse` is linear, then `L` is linear. -/
public theorem is_Linear_of_reverse {L : Language T}
    (hL : is_Linear L.reverse) : is_Linear L := by
  simpa using is_Linear_reverse hL

/-- A language is linear if and only if its reversal is linear. -/
@[simp] public theorem is_Linear_reverse_iff (L : Language T) :
    is_Linear L.reverse ↔ is_Linear L :=
  ⟨is_Linear_of_reverse, is_Linear_reverse⟩

/-- Linear languages are closed under reversal. -/
public theorem Linear_closedUnderReverse : ClosedUnderReverse (@is_Linear T) :=
  fun _ hL => is_Linear_reverse hL

end
