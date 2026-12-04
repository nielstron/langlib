module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Ultralinear.Definition
@[expose]
public section

/-! # `Ultralinear ⊆ Context-Free`

Every ultralinear grammar is context-free by definition, so `Ultralinear ⊆ CF`.
-/

variable {T : Type}

/-- Ultralinear languages form a subclass of context-free languages. -/
public theorem Ultralinear_subclass_CF :
    (Ultralinear : Set (Language T)) ⊆ (CF : Set (Language T)) :=
  fun _ hL => is_Ultralinear_imp_is_CF hL

end
