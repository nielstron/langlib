module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Classes.Linear.Definition
public import Langlib.Utilities.ClosurePredicates
import Langlib.Classes.ContextFree.Closure.Quotient
import Langlib.Classes.Linear.Closure.Homomorphism
import Langlib.Classes.Linear.Closure.IntersectionRegular
import Langlib.Classes.Linear.Pumping.Spine
@[expose]
public section

/-! # Linear languages are closed under right quotient with regular languages

Following the tag-intersect-erase decomposition
`((L.subst tagSubst) ⊓ blockLang R).subst eraseInr = L / R`
from `Langlib.Classes.ContextFree.Closure.Quotient`:

1. `L.subst tagSubst` is linear whenever `L` is linear: each terminal string `u` in a rule of a
   linear grammar has finitely many `Sum.inl`/`Sum.inr` taggings (`tagWords u`), so replacing
   each linear rule by all tagged variants preserves `grammar_linear`.
2. `blockLang R` is regular whenever `R` is regular (`blockLangDFA_accepts`), so the intersection
   `(L.subst tagSubst) ⊓ blockLang R` is linear (`is_Linear_inter_isRegular`).
3. `.subst eraseInr` is a string homomorphism (`eraseInrHom`), which preserves linearity
   (`is_Linear_homomorphicImage`).

This holds uniformly over an arbitrary alphabet `T : Type` without finiteness assumptions.
-/

open Language

variable {T : Type}

private inductive LinearRHS (T N : Type)
  | term : List T → LinearRHS T N
  | step : List T → N → List T → LinearRHS T N
  | invalid : LinearRHS T N

private def parseLinearRHS {N : Type} : List (symbol T N) → LinearRHS T N
  | [] => .term []
  | .terminal a :: rest =>
      match parseLinearRHS rest with
      | .term m => .term (a :: m)
      | .step u B v => .step (a :: u) B v
      | .invalid => .invalid
  | .nonterminal B :: rest =>
      match parseLinearRHS rest with
      | .term v => .step [] B v
      | _ => .invalid

private lemma parseLinearRHS_map_terminal {N : Type} :
    ∀ m : List T, parseLinearRHS (m.map (symbol.terminal (N := N))) = .term m
  | [] => rfl
  | a :: m => by simp [parseLinearRHS, parseLinearRHS_map_terminal m]

private lemma parseLinearRHS_sandwich {N : Type} :
    ∀ (u : List T) (B : N) (v : List T),
      parseLinearRHS (u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal) =
        .step u B v
  | [], B, v => by simp [parseLinearRHS, parseLinearRHS_map_terminal]
  | a :: u, B, v => by
      simp only [List.map_cons, List.cons_append, parseLinearRHS]
      rw [parseLinearRHS_sandwich u B v]

private lemma eq_of_parseLinearRHS_term {N : Type} :
    ∀ {s : List (symbol T N)} {m : List T},
      parseLinearRHS s = .term m → s = m.map symbol.terminal
  | [], _, h => by
      injection h with hm
      subst hm
      rfl
  | .terminal a :: rest, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_term hp]
  | .nonterminal B :: rest, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h

private lemma eq_of_parseLinearRHS_step {N : Type} :
    ∀ {s : List (symbol T N)} {u : List T} {B : N} {v : List T},
      parseLinearRHS s = .step u B v →
      s = u.map symbol.terminal ++ [symbol.nonterminal B] ++ v.map symbol.terminal
  | [], _, _, _, h => by cases h
  | .terminal a :: rest, _, _, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_step hp, List.append_assoc]
  | .nonterminal B₀ :: rest, _, _, _, h => by
      simp only [parseLinearRHS] at h
      cases hp : parseLinearRHS rest <;> rw [hp] at h <;> cases h
      simp [eq_of_parseLinearRHS_term hp]

private def tagWords : List T → List (List (T ⊕ T))
  | [] => [[]]
  | a :: u => (tagWords u).map (Sum.inl a :: ·) ++ (tagWords u).map (Sum.inr a :: ·)

private lemma mem_tagWords_iff_mem_prod :
    ∀ (u : List T) (w : List (T ⊕ T)),
      w ∈ tagWords u ↔ w ∈ (u.map tagSubst).prod
  | [], w => by
      change (w ∈ [[]]) ↔ w ∈ ({[]} : Language (T ⊕ T))
      simp only [List.mem_singleton]
      rfl
  | a :: u, w => by
      rw [show (List.map tagSubst (a :: u)).prod =
          tagSubst a * (List.map tagSubst u).prod by rfl, Language.mul_def]
      simp only [tagWords, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨[Sum.inl a], Set.mem_insert _ _, y, (mem_tagWords_iff_mem_prod u y).mp hy, rfl⟩
        · exact ⟨[Sum.inr a], Set.mem_insert_of_mem _ (Set.mem_singleton _), y,
            (mem_tagWords_iff_mem_prod u y).mp hy, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hy' := (mem_tagWords_iff_mem_prod u y).mpr hy
        change x = [Sum.inl a] ∨ x = [Sum.inr a] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨y, hy', rfl⟩
        · exact Or.inr ⟨y, hy', rfl⟩

private lemma mem_tagWords_append (u v : List T) (w : List (T ⊕ T)) :
    w ∈ tagWords (u ++ v) ↔
      ∃ u' ∈ tagWords u, ∃ v' ∈ tagWords v, w = u' ++ v' := by
  rw [mem_tagWords_iff_mem_prod, List.map_append, List.prod_append, Language.mul_def]
  constructor
  · rintro ⟨u', hu', v', hv', rfl⟩
    exact ⟨u', (mem_tagWords_iff_mem_prod u u').mpr hu',
      v', (mem_tagWords_iff_mem_prod v v').mpr hv', rfl⟩
  · rintro ⟨u', hu', v', hv', rfl⟩
    exact ⟨u', (mem_tagWords_iff_mem_prod u u').mp hu',
      v', (mem_tagWords_iff_mem_prod v v').mp hv', rfl⟩

private def tagRulesFor {N : Type} (r : grule T N) : List (grule (T ⊕ T) N) :=
  match parseLinearRHS r.output_string with
  | .term m =>
      (tagWords m).map fun m' => ⟨[], r.input_N, [], m'.map symbol.terminal⟩
  | .step u C v =>
      (tagWords u).flatMap fun u' =>
        (tagWords v).map fun v' =>
          ⟨[], r.input_N, [],
            u'.map symbol.terminal ++ [symbol.nonterminal C] ++ v'.map symbol.terminal⟩
  | .invalid => []

@[reducible]
private def tagGrammar (g : grammar T) : grammar (T ⊕ T) where
  nt := g.nt
  initial := g.initial
  rules := g.rules.flatMap tagRulesFor

private lemma tagGrammar_linear (g : grammar T) : grammar_linear (tagGrammar g) := by
  intro r hr
  change r ∈ List.flatMap tagRulesFor g.rules at hr
  obtain ⟨r₀, _, hr'⟩ := List.mem_flatMap.mp hr
  unfold tagRulesFor at hr'
  cases hp : parseLinearRHS r₀.output_string <;> simp only [hp] at hr'
  · obtain ⟨m', _, rfl⟩ := List.mem_map.mp hr'
    exact ⟨rfl, rfl, Or.inl (fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨t, rfl⟩)⟩
  · simp only [List.mem_flatMap, List.mem_map] at hr'
    obtain ⟨u', _, v', _, rfl⟩ := hr'
    exact ⟨rfl, rfl, Or.inr ⟨u', _, v', rfl⟩⟩
  · cases hr'

private lemma spine_to_tagGrammar {g : grammar T} :
    ∀ {B : g.nt} {w : List T}, Spine g B w →
      ∀ {w' : List (T ⊕ T)}, w' ∈ tagWords w →
        Nonempty (Spine (tagGrammar g) B w')
  | _, _, Spine.last B m hr, w', hw' => by
      refine ⟨Spine.last (g := tagGrammar g) B w' ?_⟩
      change _ ∈ List.flatMap tagRulesFor g.rules
      refine List.mem_flatMap.mpr ⟨_, hr, ?_⟩
      simp [tagRulesFor, parseLinearRHS_map_terminal, List.mem_map]
      exact ⟨w', hw', rfl⟩
  | _, _, Spine.cons B C u v m hr rest, w', hw' => by
      rw [mem_tagWords_append] at hw'
      obtain ⟨um', hum', v', hv', rfl⟩ := hw'
      rw [mem_tagWords_append] at hum'
      obtain ⟨u', hu', m', hm', rfl⟩ := hum'
      obtain ⟨sp_rest⟩ := spine_to_tagGrammar rest hm'
      have hrule :
          (⟨[], B, [],
            u'.map symbol.terminal ++ [symbol.nonterminal C] ++
              v'.map symbol.terminal⟩ : grule (T ⊕ T) g.nt) ∈ (tagGrammar g).rules := by
        change _ ∈ List.flatMap tagRulesFor g.rules
        refine List.mem_flatMap.mpr ⟨_, hr, ?_⟩
        simp only [tagRulesFor, parseLinearRHS_sandwich, List.mem_flatMap, List.mem_map]
        exact ⟨u', hu', v', hv', rfl⟩
      exact ⟨Spine.cons (g := tagGrammar g) B C u' v' m' hrule sp_rest⟩

private lemma spine_of_tagGrammar {g : grammar T} (hg : grammar_linear g) :
    ∀ {B : g.nt} {w' : List (T ⊕ T)},
      Spine (tagGrammar g) B w' →
      ∃ w : List T, w' ∈ tagWords w ∧ Nonempty (Spine g B w)
  | _, _, Spine.last B m' hr => by
      have hinj : Function.Injective (symbol.terminal (T := T ⊕ T) (N := g.nt)) :=
        fun _ _ hab => by injection hab
      change _ ∈ List.flatMap tagRulesFor g.rules at hr
      obtain ⟨r₀, hr₀, hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨hL, hR, _⟩ := hg r₀ hr₀
      unfold tagRulesFor at hr'
      cases hp : parseLinearRHS r₀.output_string <;> simp only [hp] at hr'
      · rename_i m
        obtain ⟨m'', hm'', heq⟩ := List.mem_map.mp hr'
        have hN : r₀.input_N = B := congrArg grule.input_N heq
        have hm_eq : m'' = m' := hinj.list_map (congrArg grule.output_string heq)
        subst hm_eq
        have hout := eq_of_parseLinearRHS_term hp
        have hr₀' : (⟨[], B, [], m.map symbol.terminal⟩ : grule T g.nt) ∈ g.rules := by
          cases r₀
          simp_all
        exact ⟨m, hm'', ⟨Spine.last (g := g) B m hr₀'⟩⟩
      · rename_i u C₀ v
        simp only [List.mem_flatMap, List.mem_map] at hr'
        obtain ⟨u', _, v', _, heq⟩ := hr'
        have hout_eq :
            u'.map symbol.terminal ++ [symbol.nonterminal C₀] ++ v'.map symbol.terminal =
              m'.map symbol.terminal :=
          congrArg grule.output_string heq
        have hmem : (symbol.nonterminal C₀ : symbol (T ⊕ T) g.nt) ∈ m'.map symbol.terminal := by
          rw [← hout_eq]
          simp
        simp [List.mem_map] at hmem
      · cases hr'
  | _, _, Spine.cons B C u' v' m' hr rest => by
      have hinj : Function.Injective (symbol.terminal (T := T ⊕ T) (N := g.nt)) :=
        fun _ _ hab => by injection hab
      change _ ∈ List.flatMap tagRulesFor g.rules at hr
      obtain ⟨r₀, hr₀, hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨hL, hR, _⟩ := hg r₀ hr₀
      unfold tagRulesFor at hr'
      cases hp : parseLinearRHS r₀.output_string <;> simp only [hp] at hr'
      · obtain ⟨m'', _, heq⟩ := List.mem_map.mp hr'
        have hout_eq :
            m''.map symbol.terminal =
              u'.map symbol.terminal ++ [symbol.nonterminal C] ++ v'.map symbol.terminal :=
          congrArg grule.output_string heq
        have hmem : (symbol.nonterminal C : symbol (T ⊕ T) g.nt) ∈ m''.map symbol.terminal := by
          rw [hout_eq]
          simp
        simp [List.mem_map] at hmem
      · rename_i u C₀ v
        simp only [List.mem_flatMap, List.mem_map] at hr'
        obtain ⟨u'', hu'', v'', hv'', heq⟩ := hr'
        have hN : r₀.input_N = B := congrArg grule.input_N heq
        have hout_eq := congrArg grule.output_string heq
        obtain ⟨hu, hC, hv⟩ := eq_of_terminal_sandwich (g := tagGrammar g) hout_eq
        subst hC
        have hu' : u' = u'' := hinj.list_map hu
        have hv' : v' = v'' := hinj.list_map hv
        subst hu' hv'
        obtain ⟨m, hm, ⟨sp_rest⟩⟩ := spine_of_tagGrammar hg rest
        have hout := eq_of_parseLinearRHS_step hp
        have hr₀' :
            (⟨[], B, [],
              u.map symbol.terminal ++ [symbol.nonterminal C] ++
                v.map symbol.terminal⟩ : grule T g.nt) ∈ g.rules := by
          cases r₀
          simp_all
        refine ⟨u ++ m ++ v, ?_, ⟨Spine.cons (g := g) B C u v m hr₀' sp_rest⟩⟩
        rw [mem_tagWords_append]
        refine ⟨u' ++ m', ?_, v', hv'', by simp [List.append_assoc]⟩
        rw [mem_tagWords_append]
        exact ⟨u', hu'', m', hm, rfl⟩
      · cases hr'

private lemma tagGrammar_language {g : grammar T} (hg : grammar_linear g) :
    grammar_language (tagGrammar g) = (grammar_language g).subst tagSubst := by
  ext w'
  constructor
  · intro hw'
    obtain ⟨sp'⟩ := exists_spine (tagGrammar_linear g) hw'
    obtain ⟨w, htag, ⟨sp⟩⟩ := spine_of_tagGrammar hg sp'
    exact ⟨w, sp.derives, (mem_tagWords_iff_mem_prod w w').mp htag⟩
  · rintro ⟨w, hw, hprod⟩
    obtain ⟨sp⟩ := exists_spine hg hw
    obtain ⟨sp'⟩ := spine_to_tagGrammar sp ((mem_tagWords_iff_mem_prod w w').mpr hprod)
    exact sp'.derives

private lemma is_Linear_subst_tagSubst {L : Language T} (hL : is_Linear L) :
    is_Linear (L.subst tagSubst) := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨tagGrammar g, tagGrammar_linear g, tagGrammar_language hg⟩

private def eraseInrHom : T ⊕ T → List T
  | Sum.inl a => [a]
  | Sum.inr _ => []

private lemma subst_eraseInr_eq_homomorphicImage (M : Language (T ⊕ T)) :
    M.subst eraseInr = M.homomorphicImage eraseInrHom := by
  unfold Language.homomorphicImage
  congr 1
  funext x
  cases x <;> rfl

/-- The right quotient of a linear language by a regular language is linear. -/
public theorem is_Linear_rightQuotient_isRegular {L R : Language T}
    (hL : is_Linear L) (hR : R.IsRegular) :
    is_Linear (L / R) := by
  rw [← subst_inter_block_subst_eq_rightQuotient L R, subst_eraseInr_eq_homomorphicImage]
  apply is_Linear_homomorphicImage
  apply is_Linear_inter_isRegular (is_Linear_subst_tagSubst hL)
  obtain ⟨σ, _, D, rfl⟩ := hR
  exact ⟨Option (Bool × σ), inferInstance, blockLangDFA D, blockLangDFA_accepts D⟩

/-- The prefix language of a linear language is linear. -/
public theorem is_Linear_prefixLang {L : Language T} (hL : is_Linear L) :
    is_Linear (Language.prefixLang L) := by
  rw [Language.prefixLang_eq_rightQuotient_univ]
  exact is_Linear_rightQuotient_isRegular hL
    ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩,
      by ext; simp [DFA.accepts, DFA.acceptsFrom, DFA.evalFrom]⟩

/-- Linear languages are closed under right quotient with regular languages. -/
public theorem Linear_closedUnderRightQuotientWithRegular :
    ClosedUnderRightQuotientWithRegular (@is_Linear T) :=
  fun _ hL _ hR => is_Linear_rightQuotient_isRegular hL hR

end
