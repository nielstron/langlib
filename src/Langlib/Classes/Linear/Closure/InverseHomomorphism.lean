module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.ContextFree.Closure.InverseHomomorphism
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.Linear.Closure.Homomorphism
import Langlib.Classes.Linear.Closure.IntersectionRegular
import Langlib.Classes.Linear.Pumping.Spine
@[expose]
public section

/-! # Linear languages are closed under inverse string homomorphism

Using the Nivat-style decomposition
`L.inverseHomomorphicImage h = ((fInv L ⊓ dLang h) : Language (α ⊕ β)).homomorphicImage piHom`
from `Langlib.Classes.ContextFree.Closure.InverseHomomorphism`:

1. `fInv L = { v : List (α ⊕ β) | v.flatMap fHom ∈ L }` is linear whenever `L` is linear and
   `α` is finite: we split each linear rule of a grammar for `L` into single-symbol `Sum.inr`
   steps with `Sum.inl a` self-loops (`a : α`) at every intermediate state.
2. `dLang h` is regular (`isRegular_dLang`), so `fInv L ⊓ dLang h` is linear
   (`is_Linear_inter_isRegular`).
3. Projecting along `piHom` preserves linearity (`is_Linear_homomorphicImage`).
-/

open Language

section fInv_linear

variable {α β : Type}

private inductive LinearRHS (β N : Type)
  | term : List β → LinearRHS β N
  | step : List β → N → List β → LinearRHS β N
  | invalid : LinearRHS β N

private def parseLinearRHS {N : Type} : List (symbol β N) → LinearRHS β N
  | [] => .term []
  | .terminal b :: rest =>
      match parseLinearRHS rest with
      | .term m => .term (b :: m)
      | .step u B v => .step (b :: u) B v
      | .invalid => .invalid
  | .nonterminal B :: rest =>
      match parseLinearRHS rest with
      | .term v => .step [] B v
      | _ => .invalid

private lemma parseLinearRHS_map_terminal {N : Type} :
    ∀ m : List β, parseLinearRHS (m.map (symbol.terminal (N := N))) = .term m
  | [] => rfl
  | b :: m => by simp [parseLinearRHS, parseLinearRHS_map_terminal m]

private lemma parseLinearRHS_sandwich {N : Type} :
    ∀ (u : List β) (B : N) (v : List β),
      parseLinearRHS (u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal) =
        .step u B v
  | [], B, v => by simp [parseLinearRHS, parseLinearRHS_map_terminal]
  | b :: u, B, v => by
      simp only [List.map_cons, List.cons_append, parseLinearRHS]
      rw [parseLinearRHS_sandwich u B v]

private lemma eq_of_parseLinearRHS_term {N : Type} :
    ∀ {s : List (symbol β N)} {m : List β},
      parseLinearRHS s = .term m → s = m.map symbol.terminal
  | [], _, h => by
      injection h with hm
      subst hm
      rfl
  | .terminal b :: rest, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_term hp]
  | .nonterminal B :: rest, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h

private lemma eq_of_parseLinearRHS_step {N : Type} :
    ∀ {s : List (symbol β N)} {u : List β} {B : N} {v : List β},
      parseLinearRHS s = .step u B v →
      s = u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal
  | [], _, _, _, h => by cases h
  | .terminal b :: rest, _, _, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_step hp, List.append_assoc]
  | .nonterminal B₀ :: rest, _, _, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_term hp]

private lemma flatMap_fHom_map_inl :
    ∀ as : List α, (as.map (Sum.inl : α → α ⊕ β)).flatMap fHom = []
  | [] => rfl
  | _ :: as => by simp [fHom, flatMap_fHom_map_inl as]

private lemma flatMap_fHom_eq_nil :
    ∀ {w : List (α ⊕ β)}, w.flatMap fHom = [] → ∃ as : List α, w = as.map Sum.inl
  | [], _ => ⟨[], rfl⟩
  | Sum.inl a :: w, h => by
      simp only [List.flatMap_cons, fHom, List.nil_append] at h
      obtain ⟨as, rfl⟩ := flatMap_fHom_eq_nil h
      exact ⟨a :: as, rfl⟩
  | Sum.inr _ :: _, h => by simp [fHom] at h

private lemma flatMap_fHom_eq_cons :
    ∀ {w : List (α ⊕ β)} {b : β} {rest : List β},
      w.flatMap fHom = b :: rest →
      ∃ (as : List α) (w' : List (α ⊕ β)),
        w = as.map Sum.inl ++ [Sum.inr b] ++ w' ∧ w'.flatMap fHom = rest
  | [], _, _, h => by simp at h
  | Sum.inl a :: w, _, _, h => by
      simp only [List.flatMap_cons, fHom, List.nil_append] at h
      obtain ⟨as, w', rfl, hw'⟩ := flatMap_fHom_eq_cons h
      exact ⟨a :: as, w', by simp [List.append_assoc], hw'⟩
  | Sum.inr b' :: w, _, _, h => by
      simp only [List.flatMap_cons, fHom, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], w, rfl, rfl⟩

private lemma flatMap_fHom_eq_append :
    ∀ (u : List β) {v : List β} {w : List (α ⊕ β)},
      w.flatMap fHom = u ++ v →
      ∃ w₁ w₂ : List (α ⊕ β), w = w₁ ++ w₂ ∧ w₁.flatMap fHom = u ∧ w₂.flatMap fHom = v
  | [], _, w, h => ⟨[], w, rfl, rfl, h⟩
  | b :: u, _, w, h => by
      simp only [List.cons_append] at h
      obtain ⟨as, w', rfl, hw'⟩ := flatMap_fHom_eq_cons h
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := flatMap_fHom_eq_append u hw'
      refine ⟨as.map Sum.inl ++ [Sum.inr b] ++ w₁, w₂, by simp [List.append_assoc], ?_, hw₂⟩
      simp [List.flatMap_append, flatMap_fHom_map_inl, fHom, hw₁]

private inductive FInvNT (N β : Type)
  | orig : N → FInvNT N β
  | term : List β → FInvNT N β
  | stepL : List β → N → List β → FInvNT N β
  | stepR : N → List β → FInvNT N β

section with_fintype

variable [Fintype α]

private noncomputable def allAlpha : List α :=
  (Finset.univ : Finset α).toList

private lemma mem_allAlpha (a : α) : a ∈ (allAlpha : List α) :=
  Finset.mem_toList.mpr (Finset.mem_univ a)

private noncomputable def termChainRules {N : Type} :
    List β → List (grule (α ⊕ β) (FInvNT N β))
  | [] =>
      ⟨[], .term [], [], []⟩ ::
        (allAlpha (α := α)).map fun a =>
          ⟨[], .term [], [], [.terminal (.inl a), .nonterminal (.term [])]⟩
  | b :: rest =>
      ⟨[], .term (b :: rest), [], [.terminal (.inr b), .nonterminal (.term rest)]⟩ ::
        ((allAlpha (α := α)).map fun a =>
          ⟨[], .term (b :: rest), [], [.terminal (.inl a), .nonterminal (.term (b :: rest))]⟩) ++
        termChainRules rest

private noncomputable def stepRChainRules {N : Type} (C : N) :
    List β → List (grule (α ⊕ β) (FInvNT N β))
  | [] =>
      ⟨[], .stepR C [], [], [.nonterminal (.orig C)]⟩ ::
        (allAlpha (α := α)).map fun a =>
          ⟨[], .stepR C [], [], [.nonterminal (.stepR C []), .terminal (.inl a)]⟩
  | b :: vr =>
      ⟨[], .stepR C (b :: vr), [], [.nonterminal (.stepR C vr), .terminal (.inr b)]⟩ ::
        ((allAlpha (α := α)).map fun a =>
          ⟨[], .stepR C (b :: vr), [], [.nonterminal (.stepR C (b :: vr)), .terminal (.inl a)]⟩) ++
        stepRChainRules C vr

private noncomputable def stepLChainRules {N : Type} (C : N) (vr : List β) :
    List β → List (grule (α ⊕ β) (FInvNT N β))
  | [] =>
      ⟨[], .stepL [] C vr, [], [.nonterminal (.stepR C vr)]⟩ ::
        ((allAlpha (α := α)).map fun a =>
          ⟨[], .stepL [] C vr, [], [.terminal (.inl a), .nonterminal (.stepL [] C vr)]⟩) ++
        stepRChainRules (α := α) C vr
  | b :: u =>
      ⟨[], .stepL (b :: u) C vr, [], [.terminal (.inr b), .nonterminal (.stepL u C vr)]⟩ ::
        ((allAlpha (α := α)).map fun a =>
          ⟨[], .stepL (b :: u) C vr, [], [.terminal (.inl a), .nonterminal (.stepL (b :: u) C vr)]⟩) ++
        stepLChainRules C vr u

private noncomputable def fInvRulesFor {N : Type} (r : grule β N) :
    List (grule (α ⊕ β) (FInvNT N β)) :=
  match parseLinearRHS r.output_string with
  | .term m =>
      ⟨[], .orig r.input_N, [], [.nonterminal (.term m)]⟩ :: termChainRules (α := α) m
  | .step u C v =>
      ⟨[], .orig r.input_N, [], [.nonterminal (.stepL u C v.reverse)]⟩ ::
        stepLChainRules (α := α) C v.reverse u
  | .invalid => []

@[reducible]
private noncomputable def fInvGrammar (g : grammar β) : grammar (α ⊕ β) where
  nt := FInvNT g.nt β
  initial := .orig g.initial
  rules := g.rules.flatMap (fInvRulesFor (α := α))

private lemma rule_linear_termChain {N : Type} :
    ∀ (m : List β) (r : grule (α ⊕ β) (FInvNT N β)),
      r ∈ termChainRules (α := α) m →
      r.input_L = [] ∧ r.input_R = [] ∧ linear_output r.output_string
  | [], r, hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨rfl, rfl, Or.inl (fun _ hx => nomatch hx)⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact ⟨rfl, rfl, Or.inr ⟨[.inl a], .term [], [], rfl⟩⟩
  | b :: rest, r, hr => by
      simp only [termChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with rfl | ⟨a, _, rfl⟩ | hr
      · exact ⟨rfl, rfl, Or.inr ⟨[.inr b], .term rest, [], rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨[.inl a], .term (b :: rest), [], rfl⟩⟩
      · exact rule_linear_termChain rest r hr

private lemma rule_linear_stepRChain {N : Type} (C : N) :
    ∀ (vr : List β) (r : grule (α ⊕ β) (FInvNT N β)),
      r ∈ stepRChainRules (α := α) C vr →
      r.input_L = [] ∧ r.input_R = [] ∧ linear_output r.output_string
  | [], r, hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨rfl, rfl, Or.inr ⟨[], .orig C, [], rfl⟩⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact ⟨rfl, rfl, Or.inr ⟨[], .stepR C [], [.inl a], rfl⟩⟩
  | b :: vr, r, hr => by
      simp only [stepRChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with rfl | ⟨a, _, rfl⟩ | hr
      · exact ⟨rfl, rfl, Or.inr ⟨[], .stepR C vr, [.inr b], rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨[], .stepR C (b :: vr), [.inl a], rfl⟩⟩
      · exact rule_linear_stepRChain C vr r hr

private lemma rule_linear_stepLChain {N : Type} (C : N) (vr : List β) :
    ∀ (u : List β) (r : grule (α ⊕ β) (FInvNT N β)),
      r ∈ stepLChainRules (α := α) C vr u →
      r.input_L = [] ∧ r.input_R = [] ∧ linear_output r.output_string
  | [], r, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with rfl | ⟨a, _, rfl⟩ | hr
      · exact ⟨rfl, rfl, Or.inr ⟨[], .stepR C vr, [], rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨[.inl a], .stepL [] C vr, [], rfl⟩⟩
      · exact rule_linear_stepRChain C vr r hr
  | b :: u, r, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with rfl | ⟨a, _, rfl⟩ | hr
      · exact ⟨rfl, rfl, Or.inr ⟨[.inr b], .stepL u C vr, [], rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨[.inl a], .stepL (b :: u) C vr, [], rfl⟩⟩
      · exact rule_linear_stepLChain C vr u r hr

private lemma fInvGrammar_linear (g : grammar β) :
    grammar_linear (fInvGrammar (α := α) g) := by
  intro r hr
  change r ∈ List.flatMap (fInvRulesFor (α := α)) g.rules at hr
  obtain ⟨r₀, _, hr'⟩ := List.mem_flatMap.mp hr
  unfold fInvRulesFor at hr'
  cases hp : parseLinearRHS r₀.output_string <;> simp only [hp] at hr'
  · rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨rfl, rfl, Or.inr ⟨[], .term _, [], rfl⟩⟩
    · exact rule_linear_termChain _ r hr'
  · rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨rfl, rfl, Or.inr ⟨[], .stepL _ _ _, [], rfl⟩⟩
    · exact rule_linear_stepLChain _ _ _ r hr'
  · cases hr'

omit [Fintype α] in
private def ValidFInvRule (g : grammar β) :
    FInvNT g.nt β → List (symbol (α ⊕ β) (FInvNT g.nt β)) → Prop
  | .orig B, out =>
      (∃ m : List β, out = [.nonterminal (.term m)] ∧
        (⟨[], B, [], m.map symbol.terminal⟩ : grule β g.nt) ∈ g.rules) ∨
      (∃ (u : List β) (C : g.nt) (v : List β),
        out = [.nonterminal (.stepL u C v.reverse)] ∧
        (⟨[], B, [], u.map symbol.terminal ++ [symbol.nonterminal C] ++
          v.map symbol.terminal⟩ : grule β g.nt) ∈ g.rules)
  | .term m, out =>
      (m = [] ∧ out = []) ∨
      (∃ a : α, out = [.terminal (.inl a), .nonterminal (.term m)]) ∨
      (∃ (b : β) (rest : List β),
        m = b :: rest ∧ out = [.terminal (.inr b), .nonterminal (.term rest)])
  | .stepR C vr, out =>
      (vr = [] ∧ out = [.nonterminal (.orig C)]) ∨
      (∃ a : α, out = [.nonterminal (.stepR C vr), .terminal (.inl a)]) ∨
      (∃ (b : β) (vr' : List β),
        vr = b :: vr' ∧ out = [.nonterminal (.stepR C vr'), .terminal (.inr b)])
  | .stepL u C vr, out =>
      (u = [] ∧ out = [.nonterminal (.stepR C vr)]) ∨
      (∃ a : α, out = [.terminal (.inl a), .nonterminal (.stepL u C vr)]) ∨
      (∃ (b : β) (u' : List β),
        u = b :: u' ∧ out = [.terminal (.inr b), .nonterminal (.stepL u' C vr)])

private lemma valid_of_mem_termChain (g : grammar β) :
    ∀ (m : List β) {X : FInvNT g.nt β} {out : List (symbol (α ⊕ β) (FInvNT g.nt β))},
      (⟨[], X, [], out⟩ : grule (α ⊕ β) (FInvNT g.nt β)) ∈ termChainRules (α := α) m →
      ValidFInvRule (α := α) g X out
  | [], _, _, hr => by
      rcases List.mem_cons.mp hr with heq | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨a, _, heq⟩ := List.mem_map.mp hr
        injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
  | b :: rest, _, _, hr => by
      simp only [termChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with heq | ⟨a, _, heq⟩ | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inr ⟨b, rest, rfl, rfl⟩)
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact valid_of_mem_termChain g rest hr

private lemma valid_of_mem_stepRChain (g : grammar β) (C : g.nt) :
    ∀ (vr : List β) {X : FInvNT g.nt β} {out : List (symbol (α ⊕ β) (FInvNT g.nt β))},
      (⟨[], X, [], out⟩ : grule (α ⊕ β) (FInvNT g.nt β)) ∈ stepRChainRules (α := α) C vr →
      ValidFInvRule (α := α) g X out
  | [], _, _, hr => by
      rcases List.mem_cons.mp hr with heq | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨a, _, heq⟩ := List.mem_map.mp hr
        injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
  | b :: vr, _, _, hr => by
      simp only [stepRChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with heq | ⟨a, _, heq⟩ | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inr ⟨b, vr, rfl, rfl⟩)
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact valid_of_mem_stepRChain g C vr hr

private lemma valid_of_mem_stepLChain (g : grammar β) (C : g.nt) (vr : List β) :
    ∀ (u : List β) {X : FInvNT g.nt β} {out : List (symbol (α ⊕ β) (FInvNT g.nt β))},
      (⟨[], X, [], out⟩ : grule (α ⊕ β) (FInvNT g.nt β)) ∈ stepLChainRules (α := α) C vr u →
      ValidFInvRule (α := α) g X out
  | [], _, _, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with heq | ⟨a, _, heq⟩ | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inl ⟨rfl, rfl⟩
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact valid_of_mem_stepRChain g C vr hr
  | b :: u, _, _, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hr
      rcases hr with heq | ⟨a, _, heq⟩ | hr
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inr ⟨b, u, rfl, rfl⟩)
      · injection heq with _ hX _ hout
        subst hX hout
        exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact valid_of_mem_stepLChain g C vr u hr

private lemma valid_of_mem_fInvGrammar {g : grammar β} (hg : grammar_linear g)
    {X : FInvNT g.nt β} {out : List (symbol (α ⊕ β) (FInvNT g.nt β))}
    (hr : (⟨[], X, [], out⟩ : grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules) :
    ValidFInvRule (α := α) g X out := by
  change _ ∈ List.flatMap (fInvRulesFor (α := α)) g.rules at hr
  obtain ⟨r₀, hr₀, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨hL, hR, _⟩ := hg r₀ hr₀
  unfold fInvRulesFor at hr'
  cases hp : parseLinearRHS r₀.output_string <;> simp only [hp] at hr'
  · rename_i m
    rcases List.mem_cons.mp hr' with heq | hr'
    · injection heq with _ hX _ hout
      subst hX hout
      have hout₀ := eq_of_parseLinearRHS_term hp
      refine Or.inl ⟨m, rfl, ?_⟩
      cases r₀
      simp_all
    · exact valid_of_mem_termChain g m hr'
  · rename_i u C v
    rcases List.mem_cons.mp hr' with heq | hr'
    · injection heq with _ hX _ hout
      subst hX hout
      have hout₀ := eq_of_parseLinearRHS_step hp
      refine Or.inr ⟨u, C, v, rfl, ?_⟩
      cases r₀
      simp_all
    · exact valid_of_mem_stepLChain g C v.reverse u hr'
  · cases hr'

omit [Fintype α] in
private def FInvSemantics (g : grammar β) :
    FInvNT g.nt β → List (α ⊕ β) → Prop
  | .orig B, w => Nonempty (Spine g B (w.flatMap fHom))
  | .term m, w => w.flatMap fHom = m
  | .stepR C vr, w => ∃ m₀, w.flatMap fHom = m₀ ++ vr.reverse ∧ Nonempty (Spine g C m₀)
  | .stepL u C vr, w => ∃ m₀, w.flatMap fHom = u ++ m₀ ++ vr.reverse ∧ Nonempty (Spine g C m₀)

private lemma fInv_spine_sound {g : grammar β} (hg : grammar_linear g) :
    ∀ {X : FInvNT g.nt β} {w : List (α ⊕ β)},
      Spine (fInvGrammar (α := α) g) X w → FInvSemantics g X w
  | X, _, Spine.last _ m' hr => by
      have hv := valid_of_mem_fInvGrammar hg hr
      cases X with
      | orig B =>
          rcases hv with ⟨m, hout, _⟩ | ⟨u, C, v, hout, _⟩
          · have hmem : (symbol.nonterminal (.term m) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem :
                (symbol.nonterminal (.stepL u C v.reverse) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
      | term m =>
          rcases hv with ⟨rfl, hout⟩ | ⟨a, hout⟩ | ⟨b, rest, _, hout⟩
          · have hinj : Function.Injective
                (symbol.terminal (T := α ⊕ β) (N := FInvNT g.nt β)) :=
              fun _ _ hab => by injection hab
            have hm' : m' = [] := hinj.list_map hout
            subst hm'
            rfl
          · have hmem : (symbol.nonterminal (.term m) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem : (symbol.nonterminal (.term rest) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
      | stepR C vr =>
          rcases hv with ⟨_, hout⟩ | ⟨a, hout⟩ | ⟨b, vr', _, hout⟩
          · have hmem : (symbol.nonterminal (.orig C) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem : (symbol.nonterminal (.stepR C vr) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem : (symbol.nonterminal (.stepR C vr') : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
      | stepL u C vr =>
          rcases hv with ⟨_, hout⟩ | ⟨a, hout⟩ | ⟨b, u', _, hout⟩
          · have hmem : (symbol.nonterminal (.stepR C vr) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem : (symbol.nonterminal (.stepL u C vr) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
          · have hmem : (symbol.nonterminal (.stepL u' C vr) : symbol (α ⊕ β) (FInvNT g.nt β)) ∈
                m'.map symbol.terminal := by rw [hout]; simp
            simp [List.mem_map] at hmem
  | X, _, Spine.cons _ Y u' v' m' hr rest => by
      have hinj : Function.Injective
          (symbol.terminal (T := α ⊕ β) (N := FInvNT g.nt β)) :=
        fun _ _ hab => by injection hab
      have hv := valid_of_mem_fInvGrammar hg hr
      have ih := fInv_spine_sound hg rest
      cases X with
      | orig B =>
          rcases hv with ⟨m, hout, hrule⟩ | ⟨u, C, v, hout, hrule⟩
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.term m)] ++ ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            simp only [FInvSemantics] at ih ⊢
            simpa [ih] using (⟨Spine.last (g := g) B m hrule⟩ : Nonempty (Spine g B m))
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepL u C v.reverse)] ++
                ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            obtain ⟨m₀, hm₀, ⟨sp₀⟩⟩ := ih
            simp only [List.reverse_reverse] at hm₀
            simp only [FInvSemantics, List.nil_append, List.append_nil, hm₀]
            exact ⟨Spine.cons (g := g) B C u v m₀ hrule sp₀⟩
      | term m =>
          rcases hv with ⟨_, hout⟩ | ⟨a, hout⟩ | ⟨b, rest_m, rfl, hout⟩
          · simp at hout
          · have hout' : ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.term m)] ++ ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [Sum.inl a] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            simpa [FInvSemantics, fHom] using ih
          · have hout' : ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.term rest_m)] ++
                ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [Sum.inr b] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            simp [FInvSemantics, fHom] at ih ⊢
            exact ih
      | stepR C vr =>
          rcases hv with ⟨rfl, hout⟩ | ⟨a, hout⟩ | ⟨b, vr', rfl, hout⟩
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.orig C)] ++ ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            exact ⟨m'.flatMap fHom, by simp, ih⟩
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepR C vr)] ++
                ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [Sum.inl a] := hinj.list_map hv'
            subst hu' hv''
            obtain ⟨m₀, hm₀, hsp⟩ := ih
            exact ⟨m₀, by simpa [List.flatMap_append, fHom] using hm₀, hsp⟩
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepR C vr')] ++
                ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [Sum.inr b] := hinj.list_map hv'
            subst hu' hv''
            obtain ⟨m₀, hm₀, hsp⟩ := ih
            refine ⟨m₀, ?_, hsp⟩
            simp [List.flatMap_append, fHom, hm₀, List.append_assoc]
      | stepL u C vr =>
          rcases hv with ⟨rfl, hout⟩ | ⟨a, hout⟩ | ⟨b, u_rest, rfl, hout⟩
          · have hout' : ([] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepR C vr)] ++
                ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            simpa [FInvSemantics] using ih
          · have hout' : ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepL u C vr)] ++
                ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [Sum.inl a] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            obtain ⟨m₀, hm₀, hsp⟩ := ih
            exact ⟨m₀, by simpa [fHom] using hm₀, hsp⟩
          · have hout' : ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal ++
                [symbol.nonterminal (.stepL u_rest C vr)] ++
                ([] : List (α ⊕ β)).map symbol.terminal =
                u'.map symbol.terminal ++ [symbol.nonterminal Y] ++ v'.map symbol.terminal := by
              simpa using hout.symm
            obtain ⟨hu, hY, hv'⟩ := eq_of_terminal_sandwich (g := fInvGrammar (α := α) g) hout'
            subst hY
            have hu' : u' = [Sum.inr b] := hinj.list_map hu
            have hv'' : v' = [] := hinj.list_map hv'
            subst hu' hv''
            obtain ⟨m₀, hm₀, hsp⟩ := ih
            refine ⟨m₀, ?_, hsp⟩
            simp [fHom, hm₀]

private lemma sub_termChain_suffix {N : Type} :
    ∀ {m₁ m₂ : List β}, m₂ <:+ m₁ →
      ∀ {r}, r ∈ termChainRules (α := α) (N := N) m₂ → r ∈ termChainRules (α := α) m₁
  | _, _, ⟨pre, hpre⟩, _, hr => by
      subst hpre
      induction pre with
      | nil => exact hr
      | cons b pre ih =>
          simp only [List.cons_append, termChainRules, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr ih)

private lemma sub_stepRChain_suffix {N : Type} (C : N) :
    ∀ {vr₁ vr₂ : List β}, vr₂ <:+ vr₁ →
      ∀ {r}, r ∈ stepRChainRules (α := α) C vr₂ → r ∈ stepRChainRules (α := α) C vr₁
  | _, _, ⟨pre, hpre⟩, _, hr => by
      subst hpre
      induction pre with
      | nil => exact hr
      | cons b pre ih =>
          simp only [List.cons_append, stepRChainRules, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr ih)

private lemma sub_stepR_in_stepL {N : Type} (C : N) (vr : List β) :
    ∀ (u : List β) {r}, r ∈ stepRChainRules (α := α) C vr → r ∈ stepLChainRules (α := α) C vr u
  | [], _, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hr)
  | b :: u, _, hr => by
      simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (sub_stepR_in_stepL C vr u hr))

private lemma sub_stepLChain_suffix {N : Type} (C : N) (vr : List β) :
    ∀ {u₁ u₂ : List β}, u₂ <:+ u₁ →
      ∀ {r}, r ∈ stepLChainRules (α := α) C vr u₂ → r ∈ stepLChainRules (α := α) C vr u₁
  | _, _, ⟨pre, hpre⟩, _, hr => by
      subst hpre
      induction pre with
      | nil => exact hr
      | cons b pre ih =>
          simp only [List.cons_append, stepLChainRules, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr ih)

private lemma spine_term_inl_prepend {g : grammar β} {m : List β}
    (hsub : ∀ r ∈ termChainRules (α := α) m, r ∈ (fInvGrammar (α := α) g).rules) :
    ∀ (as : List α) {w : List (α ⊕ β)},
      Spine (fInvGrammar (α := α) g) (.term m) w →
      Nonempty (Spine (fInvGrammar (α := α) g) (.term m) (as.map Sum.inl ++ w))
  | [], _, sp => ⟨sp⟩
  | a :: as, _, sp => by
      obtain ⟨sp'⟩ := spine_term_inl_prepend hsub as sp
      have hrule :
          (⟨[], .term m, [],
            ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.term m)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules := by
        apply hsub
        cases m with
        | nil =>
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, mem_allAlpha a, rfl⟩)
        | cons b rest =>
            simp only [termChainRules, List.cons_append, List.mem_cons, List.mem_append,
              List.mem_map]
            exact Or.inr (Or.inl ⟨a, mem_allAlpha a, rfl⟩)
      exact ⟨by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g) (.term m) (.term m) [Sum.inl a] [] _
            hrule sp')⟩

private lemma spine_term_complete {g : grammar β} :
    ∀ (m : List β),
      (∀ r ∈ termChainRules (α := α) m, r ∈ (fInvGrammar (α := α) g).rules) →
      ∀ {w : List (α ⊕ β)},
        w.flatMap fHom = m →
        Nonempty (Spine (fInvGrammar (α := α) g) (.term m) w)
  | [], hsub, w, hw => by
      obtain ⟨as, rfl⟩ := flatMap_fHom_eq_nil hw
      have hbase : Spine (fInvGrammar (α := α) g) (.term []) [] :=
        Spine.last (g := fInvGrammar (α := α) g) (.term []) []
          (hsub _ (List.mem_cons_self ..))
      simpa using spine_term_inl_prepend hsub as hbase
  | b :: rest, hsub, w, hw => by
      obtain ⟨as, w', rfl, hw'⟩ := flatMap_fHom_eq_cons hw
      have hsub_rest : ∀ r ∈ termChainRules (α := α) rest,
          r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hr => hsub r (sub_termChain_suffix ⟨[b], rfl⟩ hr)
      obtain ⟨sp_rest⟩ := spine_term_complete rest hsub_rest hw'
      have hstep_rule :
          (⟨[], .term (b :: rest), [],
            ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal ++
              [symbol.nonterminal (.term rest)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules :=
        hsub _ (List.mem_cons_self ..)
      have sp_b : Spine (fInvGrammar (α := α) g) (.term (b :: rest)) (Sum.inr b :: w') := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.term (b :: rest)) (.term rest) [Sum.inr b] [] w' hstep_rule sp_rest)
      simpa [List.append_assoc] using spine_term_inl_prepend hsub as sp_b

private lemma spine_stepR_inl_append {g : grammar β} {C : g.nt} {vr : List β}
    (hsub : ∀ r ∈ stepRChainRules (α := α) C vr, r ∈ (fInvGrammar (α := α) g).rules) :
    ∀ (as : List α) {w : List (α ⊕ β)},
      Spine (fInvGrammar (α := α) g) (.stepR C vr) w →
      Nonempty (Spine (fInvGrammar (α := α) g) (.stepR C vr) (w ++ as.map Sum.inl))
  | [], _, sp => ⟨by simpa using sp⟩
  | a :: as, w, sp => by
      have hrule :
          (⟨[], .stepR C vr, [],
            ([] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.stepR C vr)] ++
              ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules := by
        apply hsub
        cases vr with
        | nil =>
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, mem_allAlpha a, rfl⟩)
        | cons b rest =>
            simp only [stepRChainRules, List.cons_append, List.mem_cons, List.mem_append,
              List.mem_map]
            exact Or.inr (Or.inl ⟨a, mem_allAlpha a, rfl⟩)
      have sp1 : Spine (fInvGrammar (α := α) g) (.stepR C vr) (w ++ [Sum.inl a]) := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepR C vr) (.stepR C vr) [] [Sum.inl a] w hrule sp)
      obtain ⟨sp2⟩ := spine_stepR_inl_append hsub as sp1
      exact ⟨by simpa [List.append_assoc] using sp2⟩

private lemma spine_stepR_complete {g : grammar β} {C : g.nt} {w_m : List (α ⊕ β)}
    (sp_m : Spine (fInvGrammar (α := α) g) (.orig C) w_m) :
    ∀ (vr : List β),
      (∀ r ∈ stepRChainRules (α := α) C vr, r ∈ (fInvGrammar (α := α) g).rules) →
      ∀ {w_v : List (α ⊕ β)},
        w_v.flatMap fHom = vr.reverse →
        Nonempty (Spine (fInvGrammar (α := α) g) (.stepR C vr) (w_m ++ w_v))
  | [], hsub, w_v, hw_v => by
      obtain ⟨as, rfl⟩ := flatMap_fHom_eq_nil hw_v
      have hbase_rule :
          (⟨[], .stepR C [], [],
            ([] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.orig C)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules :=
        hsub _ (List.mem_cons_self ..)
      have hbase : Spine (fInvGrammar (α := α) g) (.stepR C []) w_m := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepR C []) (.orig C) [] [] w_m hbase_rule sp_m)
      exact spine_stepR_inl_append hsub as hbase
  | b :: vr, hsub, w_v, hw_v => by
      simp only [List.reverse_cons] at hw_v
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := flatMap_fHom_eq_append vr.reverse hw_v
      obtain ⟨as₁, w₂', rfl, hw₂'⟩ := flatMap_fHom_eq_cons hw₂
      obtain ⟨as₂, rfl⟩ := flatMap_fHom_eq_nil hw₂'
      have hsub_vr : ∀ r ∈ stepRChainRules (α := α) C vr,
          r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hr => hsub r (sub_stepRChain_suffix C ⟨[b], rfl⟩ hr)
      have hw₁_as₁ : (w₁ ++ as₁.map Sum.inl).flatMap fHom = vr.reverse := by
        simp [List.flatMap_append, hw₁, flatMap_fHom_map_inl]
      obtain ⟨sp_vr⟩ := spine_stepR_complete sp_m vr hsub_vr hw₁_as₁
      have hstep_rule :
          (⟨[], .stepR C (b :: vr), [],
            ([] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.stepR C vr)] ++
              ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules :=
        hsub _ (List.mem_cons_self ..)
      have sp_b : Spine (fInvGrammar (α := α) g) (.stepR C (b :: vr))
          ((w_m ++ (w₁ ++ as₁.map Sum.inl)) ++ [Sum.inr b]) := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepR C (b :: vr)) (.stepR C vr) [] [Sum.inr b] _ hstep_rule sp_vr)
      obtain ⟨sp_end⟩ := spine_stepR_inl_append hsub as₂ sp_b
      exact ⟨by simpa [List.append_assoc] using sp_end⟩

private lemma spine_stepL_inl_prepend {g : grammar β} {C : g.nt} {u vr : List β}
    (hsub : ∀ r ∈ stepLChainRules (α := α) C vr u, r ∈ (fInvGrammar (α := α) g).rules) :
    ∀ (as : List α) {w : List (α ⊕ β)},
      Spine (fInvGrammar (α := α) g) (.stepL u C vr) w →
      Nonempty (Spine (fInvGrammar (α := α) g) (.stepL u C vr) (as.map Sum.inl ++ w))
  | [], _, sp => ⟨sp⟩
  | a :: as, _, sp => by
      obtain ⟨sp'⟩ := spine_stepL_inl_prepend hsub as sp
      have hrule :
          (⟨[], .stepL u C vr, [],
            ([Sum.inl a] : List (α ⊕ β)).map symbol.terminal ++
              [symbol.nonterminal (.stepL u C vr)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules := by
        apply hsub
        cases u with
        | nil =>
            simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
              List.mem_map]
            exact Or.inr (Or.inl ⟨a, mem_allAlpha a, rfl⟩)
        | cons b rest =>
            simp only [stepLChainRules, List.cons_append, List.mem_cons, List.mem_append,
              List.mem_map]
            exact Or.inr (Or.inl ⟨a, mem_allAlpha a, rfl⟩)
      exact ⟨by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepL u C vr) (.stepL u C vr) [Sum.inl a] [] _ hrule sp')⟩

private lemma spine_stepL_complete {g : grammar β} {C : g.nt} {vr : List β} {w_mv : List (α ⊕ β)}
    (sp_r : Spine (fInvGrammar (α := α) g) (.stepR C vr) w_mv) :
    ∀ (u : List β),
      (∀ r ∈ stepLChainRules (α := α) C vr u, r ∈ (fInvGrammar (α := α) g).rules) →
      ∀ {w_u : List (α ⊕ β)},
        w_u.flatMap fHom = u →
        Nonempty (Spine (fInvGrammar (α := α) g) (.stepL u C vr) (w_u ++ w_mv))
  | [], hsub, w_u, hw_u => by
      obtain ⟨as, rfl⟩ := flatMap_fHom_eq_nil hw_u
      have hbase_rule :
          (⟨[], .stepL [] C vr, [],
            ([] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.stepR C vr)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules :=
        hsub _ (List.mem_cons_self ..)
      have hbase : Spine (fInvGrammar (α := α) g) (.stepL [] C vr) w_mv := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepL [] C vr) (.stepR C vr) [] [] w_mv hbase_rule sp_r)
      exact spine_stepL_inl_prepend hsub as hbase
  | b :: u, hsub, w_u, hw_u => by
      obtain ⟨as, w_u', rfl, hw_u'⟩ := flatMap_fHom_eq_cons hw_u
      have hsub_u : ∀ r ∈ stepLChainRules (α := α) C vr u,
          r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hr => hsub r (sub_stepLChain_suffix C vr ⟨[b], rfl⟩ hr)
      obtain ⟨sp_u⟩ := spine_stepL_complete sp_r u hsub_u hw_u'
      have hstep_rule :
          (⟨[], .stepL (b :: u) C vr, [],
            ([Sum.inr b] : List (α ⊕ β)).map symbol.terminal ++
              [symbol.nonterminal (.stepL u C vr)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules :=
        hsub _ (List.mem_cons_self ..)
      have sp_b : Spine (fInvGrammar (α := α) g) (.stepL (b :: u) C vr)
          (Sum.inr b :: (w_u' ++ w_mv)) := by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.stepL (b :: u) C vr) (.stepL u C vr) [Sum.inr b] [] _ hstep_rule sp_u)
      simpa [List.append_assoc] using spine_stepL_inl_prepend hsub as sp_b

private lemma fInv_spine_complete {g : grammar β} :
    ∀ {B : g.nt} {x : List β},
      Spine g B x →
      ∀ {w : List (α ⊕ β)}, w.flatMap fHom = x →
        Nonempty (Spine (fInvGrammar (α := α) g) (.orig B) w)
  | _, _, Spine.last B m hr, w, hw => by
      have hsub_all : ∀ r ∈ fInvRulesFor (α := α) ⟨[], B, [], m.map symbol.terminal⟩,
          r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hmem => List.mem_flatMap.mpr ⟨_, hr, hmem⟩
      have hp : parseLinearRHS (m.map (symbol.terminal (N := g.nt))) = .term m :=
        parseLinearRHS_map_terminal m
      have hsub : ∀ r ∈ termChainRules (α := α) m, r ∈ (fInvGrammar (α := α) g).rules := by
        intro r hmem
        apply hsub_all
        simp [fInvRulesFor, hp, hmem]
      obtain ⟨sp_term⟩ := spine_term_complete m hsub hw
      have hentry :
          (⟨[], .orig B, [],
            ([] : List (α ⊕ β)).map symbol.terminal ++ [symbol.nonterminal (.term m)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules := by
        apply hsub_all
        simp [fInvRulesFor, hp]
      exact ⟨by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.orig B) (.term m) [] [] w hentry sp_term)⟩
  | _, _, Spine.cons B C u v m hr rest, w, hw => by
      rw [List.append_assoc] at hw
      obtain ⟨w_u, w_mv, rfl, hw_u, hw_mv⟩ := flatMap_fHom_eq_append u hw
      obtain ⟨w_m, w_v, rfl, hw_m, hw_v⟩ := flatMap_fHom_eq_append m hw_mv
      obtain ⟨sp_m⟩ := fInv_spine_complete rest hw_m
      have hsub_all :
          ∀ r ∈ fInvRulesFor (α := α)
              ⟨[], B, [], u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal⟩,
            r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hmem => List.mem_flatMap.mpr ⟨_, hr, hmem⟩
      have hp : parseLinearRHS
          (u.map symbol.terminal ++ [symbol.nonterminal C] ++ v.map symbol.terminal) =
          .step u C v :=
        parseLinearRHS_sandwich u C v
      have hsub_L : ∀ r ∈ stepLChainRules (α := α) C v.reverse u,
          r ∈ (fInvGrammar (α := α) g).rules := by
        intro r hmem
        apply hsub_all
        unfold fInvRulesFor
        rw [hp]
        exact List.mem_cons_of_mem _ hmem
      have hsub_R : ∀ r ∈ stepRChainRules (α := α) C v.reverse,
          r ∈ (fInvGrammar (α := α) g).rules :=
        fun r hmem => hsub_L r (sub_stepR_in_stepL C v.reverse u hmem)
      obtain ⟨sp_R⟩ := spine_stepR_complete sp_m v.reverse hsub_R (by simpa using hw_v)
      obtain ⟨sp_L⟩ := spine_stepL_complete sp_R u hsub_L hw_u
      have hentry :
          (⟨[], .orig B, [],
            ([] : List (α ⊕ β)).map symbol.terminal ++
              [symbol.nonterminal (.stepL u C v.reverse)] ++
              ([] : List (α ⊕ β)).map symbol.terminal⟩ :
            grule (α ⊕ β) (FInvNT g.nt β)) ∈ (fInvGrammar (α := α) g).rules := by
        apply hsub_all
        unfold fInvRulesFor
        rw [hp]
        exact List.mem_cons_self ..
      exact ⟨by
        simpa using
          (Spine.cons (g := fInvGrammar (α := α) g)
            (.orig B) (.stepL u C v.reverse) [] [] _ hentry sp_L)⟩

private lemma fInvGrammar_language {g : grammar β} (hg : grammar_linear g) :
    grammar_language (fInvGrammar (α := α) g) = fInv (grammar_language g) := by
  ext w
  constructor
  · intro hw
    obtain ⟨sp⟩ := exists_spine (fInvGrammar_linear (α := α) g) hw
    obtain ⟨sp_g⟩ := fInv_spine_sound hg sp
    exact sp_g.derives
  · intro hw
    change w.flatMap fHom ∈ grammar_language g at hw
    obtain ⟨sp_g⟩ := exists_spine hg hw
    obtain ⟨sp⟩ := fInv_spine_complete (α := α) sp_g rfl
    exact sp.derives

/-- If `L` is linear and `α` is finite, then `fInv L` over `α ⊕ β` is linear. -/
public theorem is_Linear_fInv {L : Language β} (hL : is_Linear L) :
    is_Linear (fInv L : Language (α ⊕ β)) := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨fInvGrammar (α := α) g, fInvGrammar_linear g, fInvGrammar_language hg⟩

/-- Linear languages are closed under inverse string homomorphism (when the source alphabet
is finite). -/
public theorem is_Linear_inverseHomomorphicImage
    (L : Language β) (h : α → List β) (hL : is_Linear L) :
    is_Linear (L.inverseHomomorphicImage h) := by
  rw [inverseHomomorphicImage_eq]
  apply is_Linear_homomorphicImage
  exact is_Linear_inter_isRegular (is_Linear_fInv hL) (isRegular_dLang h)

end with_fintype

end fInv_linear

/-- Linear languages are closed under inverse string homomorphism. -/
public theorem Linear_closedUnderInverseHomomorphism :
    ClosedUnderInverseHomomorphism is_Linear := by
  intro α β _ _ L h hL
  simpa [Language.inverseHomomorphicImage, extendHom, List.flatMap_def] using
    is_Linear_inverseHomomorphicImage (α := α) (β := β) L h hL

end
