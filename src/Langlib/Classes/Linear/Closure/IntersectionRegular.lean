module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.ContextFree.Closure.IntersectionRegular
import Langlib.Classes.Linear.Inclusion.ContextFree
import Langlib.Grammars.ContextFree.UnrestrictedCharacterization
@[expose]
public section

/-! # Linear languages are closed under intersection with regular languages

In the standard CFG × DFA product construction (`productGrammar`), threading DFA states
through a symbol string (`threadSymbols`) replaces each nonterminal `B` by a triple
`some (p, B, q)` while leaving terminals untouched. Hence at-most-one-nonterminal
(`linear_output`) is preserved, showing that `Linear` is closed under intersection with
regular languages.
-/

open Classical

variable {T : Type}

private lemma threadSymbols_all_terminal {σ : Type} [Fintype σ] (M : DFA T σ) {N : Type} :
    ∀ (syms : List (symbol T N)) (p q : σ) (out : List (symbol T (Option (σ × N × σ)))),
      (∀ x ∈ syms, ∃ t, x = symbol.terminal t) →
      (out, q) ∈ threadSymbols M syms p →
      ∀ x ∈ out, ∃ t, x = symbol.terminal t
  | [], p, q, out, _, hmem => by
      simp [threadSymbols] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      intro x hx
      cases hx
  | sym :: rest, p, q, out, hterm, hmem => by
      obtain ⟨a, rfl⟩ := hterm sym (List.mem_cons_self ..)
      simp only [threadSymbols, List.mem_map, Prod.exists, Prod.mk.injEq] at hmem
      obtain ⟨out', q', hmem', rfl, rfl⟩ := hmem
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, rfl⟩
      · exact threadSymbols_all_terminal M rest (M.step p a) q' out'
          (fun y hy => hterm y (List.mem_cons_of_mem _ hy)) hmem' x hx

private lemma threadSymbols_map_terminal_append {σ : Type} [Fintype σ] (M : DFA T σ) {N : Type} :
    ∀ (u : List T) (rest : List (symbol T N)) (p q : σ)
      (out : List (symbol T (Option (σ × N × σ)))),
      (out, q) ∈ threadSymbols M (u.map symbol.terminal ++ rest) p →
      ∃ (p' : σ) (out' : List (symbol T (Option (σ × N × σ)))),
        out = u.map symbol.terminal ++ out' ∧ (out', q) ∈ threadSymbols M rest p'
  | [], rest, p, q, out, hmem => ⟨p, out, rfl, hmem⟩
  | a :: u, rest, p, q, out, hmem => by
      simp only [List.map_cons, List.cons_append, threadSymbols, List.mem_map, Prod.exists,
        Prod.mk.injEq] at hmem
      obtain ⟨out₁, q', hmem₁, rfl, rfl⟩ := hmem
      obtain ⟨p', out', rfl, hmem'⟩ :=
        threadSymbols_map_terminal_append M u rest (M.step p a) q' out₁ hmem₁
      exact ⟨p', out', rfl, hmem'⟩

private lemma linear_output_of_threadSymbols {σ : Type} [Fintype σ] (M : DFA T σ) {N : Type}
    {syms : List (symbol T N)} (hlin : linear_output syms)
    {p q : σ} {out : List (symbol T (Option (σ × N × σ)))}
    (hmem : (out, q) ∈ threadSymbols M syms p) :
    linear_output out := by
  rcases hlin with hterm | ⟨u, B, v, rfl⟩
  · exact Or.inl (threadSymbols_all_terminal M syms p q out hterm hmem)
  · right
    rw [List.append_assoc] at hmem
    obtain ⟨p₁, out₁, rfl, hmem₁⟩ :=
      threadSymbols_map_terminal_append M u ([symbol.nonterminal B] ++ v.map symbol.terminal)
        p q out hmem
    simp only [List.singleton_append, threadSymbols, List.mem_flatMap, List.mem_map,
      Prod.exists, Prod.mk.injEq] at hmem₁
    obtain ⟨qmid, _, out₂, q₂, hmem₂, rfl, rfl⟩ := hmem₁
    have hv_eq : (v.map (symbol.terminal (N := N))) = v.map symbol.terminal ++ [] := by simp
    rw [hv_eq] at hmem₂
    obtain ⟨p₂, out₃, rfl, hmem₃⟩ :=
      threadSymbols_map_terminal_append M v [] qmid q₂ out₂ hmem₂
    simp only [threadSymbols, List.mem_singleton, Prod.mk.injEq] at hmem₃
    rcases hmem₃ with ⟨rfl, rfl⟩
    refine ⟨u, some (p₁, B, qmid), v, ?_⟩
    simp [List.append_assoc]

private lemma grammar_of_cfg_productGrammar_linear {g : grammar T} (hg : grammar_linear g)
    {σ : Type} [Fintype σ] (M : DFA T σ) :
    grammar_linear
      (grammar_of_cfg (productGrammar (cfg_of_grammar g (grammar_context_free_of_linear hg)) M)) := by
  set cfg := cfg_of_grammar g (grammar_context_free_of_linear hg)
  intro r hr
  change r ∈ List.map (fun r' => grule.mk [] r'.1 [] r'.2) (productGrammar cfg M).rules at hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  refine ⟨rfl, rfl, ?_⟩
  unfold productGrammar at hr'
  rcases List.mem_append.mp hr' with hstart | hbody
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hstart
    exact Or.inr ⟨[], some (M.start, cfg.initial, f), [], rfl⟩
  · simp only [List.mem_flatMap, List.mem_map, Prod.exists] at hbody
    obtain ⟨A, rhs, hrule, p, _, out, q, hthread, rfl⟩ := hbody
    change (A, rhs) ∈ List.map cfrule_of_grule g.rules at hrule
    obtain ⟨r₀, hr₀, heq⟩ := List.mem_map.mp hrule
    have hrhs : r₀.output_string = rhs := congrArg Prod.snd heq
    rw [← hrhs] at hthread
    exact linear_output_of_threadSymbols M (hg r₀ hr₀).2.2 hthread

/-- The intersection of a linear language with a regular language is linear. -/
public theorem is_Linear_inter_isRegular {L R : Language T}
    (hL : is_Linear L) (hR : R.IsRegular) :
    is_Linear (L ⊓ R) := by
  obtain ⟨g, hg, rfl⟩ := hL
  obtain ⟨σ, _, M, rfl⟩ := hR
  let hg_cf := grammar_context_free_of_linear hg
  refine ⟨grammar_of_cfg (productGrammar (cfg_of_grammar g hg_cf) M),
    grammar_of_cfg_productGrammar_linear hg M, ?_⟩
  rw [← CF_language_eq_grammar_language, productGrammar_language, cfg_of_grammar_language_eq]

/-- Linear languages are closed under intersection with regular languages. -/
public theorem Linear_closedUnderIntersectionWithRegular :
    ClosedUnderIntersectionWithRegular (@is_Linear T) :=
  fun _ hL _ hR => is_Linear_inter_isRegular hL hR

end
