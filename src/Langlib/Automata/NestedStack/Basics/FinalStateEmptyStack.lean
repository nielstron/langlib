module

/-
Copyright (c) 2026 Langlib Contributors. All rights reserved.
Released under Apache 2.0 license; see licenses/Apache-2.0.txt.
-/
public import Langlib.Automata.NestedStack.Definition
import Mathlib.Data.Set.Finite.List
@[expose]
public section

/-! # Equivalence of Empty-Stack and Final-State Acceptance for NSAs

This file proves that one-way nested stack automata recognize the exact same class of
languages under empty-stack acceptance (`acceptsByEmptyStack`) and final-state acceptance
(`acceptsByFinalState`).

Both directions share a sentinel-wrapping simulation over stack alphabet `Option S`, where
`none` acts as a bottom sentinel standing in for `M`'s outermost `botMarker`:
- **Empty-stack to final-state (`NSA_ES_subset_FS`)**: when `M` destroys its outermost
  stack, the wrapper transitions to `.emptied q ∈ final_states`.
- **Final-state to empty-stack (`NSA_FS_subset_ES`)**: from any `.sim q` or `.emptied q`
  with `q ∈ M.final_states`, an ε-transition enters `.flush`, which erases all remaining
  nested stacks without consuming input.
-/

namespace NSA

/-! ### Pure List & Token Lifting Helpers -/

private def liftTok {S : Type} : StackToken S → StackToken (Option S)
  | .topMarker => .topMarker
  | .sym Z => .sym (some Z)
  | .botMarker => .botMarker

private def liftScanSym {S : Type} : StackScanSym S → StackScanSym (Option S)
  | .sym Z => .sym (some Z)
  | .botMarker => .botMarker

private theorem liftTok_toToken {S : Type} (s : StackScanSym S) :
    liftTok s.toToken = (liftScanSym s).toToken := by
  cases s <;> rfl

private def liftLeft {S : Type} (l : List (StackToken S)) : List (StackToken (Option S)) :=
  l.map liftTok

/-- Lift a non-empty `right` tape of `M` (ending in `.botMarker`) by replacing its final
(outermost) `.botMarker` with `[.sym none, .botMarker]`. -/
private def liftRight {S : Type} : List (StackToken S) → List (StackToken (Option S))
  | [] => []
  | [_] => [.sym none, .botMarker]
  | tok :: t :: rest => liftTok tok :: liftRight (t :: rest)

private theorem liftRight_ne_nil_of_ne_nil {S : Type} {r : List (StackToken S)} (hr : r ≠ []) :
    liftRight r ≠ [] := by
  rcases r with _ | ⟨tok, _ | ⟨t, rest⟩⟩
  · exact False.elim (hr rfl)
  · simp [liftRight]
  · simp [liftRight]

private theorem liftRight_cons_of_ne_nil {S : Type} (tok : StackToken S)
    {rest : List (StackToken S)} (hrest : rest ≠ []) :
    liftRight (tok :: rest) = liftTok tok :: liftRight rest := by
  rcases rest with _ | ⟨t, rest'⟩
  · exact False.elim (hrest rfl)
  · rfl

private theorem liftRight_append_of_ne_nil {S : Type} (xs : List (StackToken S))
    {ys : List (StackToken S)} (hys : ys ≠ []) :
    liftRight (xs ++ ys) = xs.map liftTok ++ liftRight ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hne : xs ++ ys ≠ [] := List.append_ne_nil_of_right_ne_nil xs hys
      rw [List.cons_append, liftRight_cons_of_ne_nil a hne, ih, List.map_cons, List.cons_append]

private theorem liftTok_map_sym {S : Type} (xs : List S) :
    (xs.map StackToken.sym).map liftTok = (xs.map some).map StackToken.sym := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [liftTok, ih]

section AcceptanceEquivalence

variable {Q T S : Type} [Fintype Q] [Fintype T] [Fintype S]

/-! ### Control States & Transitions of the Wrapper Machine -/

private inductive WrapState (Q : Type) where
  | init : WrapState Q
  | sim : Q → WrapState Q
  | emptied : Q → WrapState Q
  | flush : WrapState Q
deriving DecidableEq

private instance : Fintype (WrapState Q) :=
  Fintype.ofEquiv (Unit ⊕ Q ⊕ Q ⊕ Unit)
    { toFun := fun
        | .inl () => .init
        | .inr (.inl q) => .sim q
        | .inr (.inr (.inl q)) => .emptied q
        | .inr (.inr (.inr ())) => .flush
      invFun := fun
        | .init => .inl ()
        | .sim q => .inr (.inl q)
        | .emptied q => .inr (.inr (.inl q))
        | .flush => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with ⟨⟩ | q | q | ⟨⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def liftInnerAction : NSAAction Q S → NSAAction (WrapState Q) (Option S)
  | .pushdown p push => .pushdown (.sim p) (push.map some)
  | .readMove p dir => .readMove (.sim p) dir
  | .createStack p init => .createStack (.sim p) (init.map some)
  | .destroyStack p => .destroyStack (.sim p)

private def liftOuterBotAction : NSAAction Q S → Option (NSAAction (WrapState Q) (Option S))
  | .pushdown _ _ => none
  | .createStack _ _ => none
  | .readMove p .stay => some (.readMove (.sim p) .stay)
  | .readMove _ .down => none
  | .readMove p .up => some (.readMove (.sim p) .up)
  | .destroyStack p => some (.pushdown (.emptied p) [none])

private def wrapTransitions (M : NSA Q T S) (enableFlush : Bool)
    (st : WrapState Q) (a? : Option T) (s : StackScanSym (Option S)) :
    Set (NSAAction (WrapState Q) (Option S)) :=
  match st with
  | .init =>
      match a?, s with
      | none, .sym none => { .pushdown (.sim M.initial_state) [some M.start_symbol, none] }
      | _, _ => ∅
  | .sim q =>
      let base : Set (NSAAction (WrapState Q) (Option S)) :=
        match s with
        | .sym (some Z) => liftInnerAction '' M.transitions q a? (.sym Z)
        | .botMarker => liftInnerAction '' M.transitions q a? .botMarker
        | .sym none =>
            { act' | ∃ act ∈ M.transitions q a? .botMarker, liftOuterBotAction act = some act' }
      let flushJump : Set (NSAAction (WrapState Q) (Option S)) :=
        if enableFlush && a?.isNone then
          { act' | q ∈ M.final_states ∧ act' = .readMove .flush .stay }
        else ∅
      base ∪ flushJump
  | .emptied q =>
      if enableFlush && a?.isNone then
        { act' | q ∈ M.final_states ∧ act' = .readMove .flush .stay }
      else ∅
  | .flush =>
      match a?, s with
      | none, .sym _ => { .pushdown .flush [], .readMove .flush .up }
      | none, .botMarker => { .destroyStack .flush, .readMove .flush .up }
      | some _, _ => ∅

private theorem wrapTransitions_finite (M : NSA Q T S) (enableFlush : Bool)
    (st : WrapState Q) (a? : Option T) (s : StackScanSym (Option S)) :
    (wrapTransitions M enableFlush st a? s).Finite := by
  cases st with
  | init =>
      cases a? <;> cases s with
      | sym o => cases o <;> simp [wrapTransitions]
      | botMarker => simp [wrapTransitions]
  | sim q =>
      dsimp only [wrapTransitions]
      apply Set.Finite.union
      · cases s with
        | sym o =>
            cases o with
            | some Z => exact (M.finite q a? (.sym Z)).image liftInnerAction
            | none =>
                have hsub :
                    { act' | ∃ act ∈ M.transitions q a? .botMarker,
                        liftOuterBotAction act = some act' } ⊆
                      (fun act => (liftOuterBotAction act).getD (.destroyStack .init)) ''
                        M.transitions q a? .botMarker := by
                  rintro act' ⟨act, hmem, hsome⟩
                  exact ⟨act, hmem, by simp [hsome]⟩
                exact ((M.finite q a? .botMarker).image _).subset hsub
        | botMarker => exact (M.finite q a? .botMarker).image liftInnerAction
      · split_ifs
        · apply Set.Finite.subset (Set.finite_singleton (.readMove .flush .stay))
          rintro _ ⟨_, rfl⟩
          simp
        · exact Set.finite_empty
  | emptied q =>
      dsimp only [wrapTransitions]
      split_ifs
      · apply Set.Finite.subset (Set.finite_singleton (.readMove .flush .stay))
        rintro _ ⟨_, rfl⟩
        simp
      · exact Set.finite_empty
  | flush =>
      cases a? <;> cases s <;> simp [wrapTransitions]

private def wrapNSA (M : NSA Q T S) (finalStates : Set (WrapState Q)) (enableFlush : Bool) :
    NSA (WrapState Q) T (Option S) where
  initial_state := .init
  start_symbol := none
  final_states := finalStates
  transitions := wrapTransitions M enableFlush
  finite := wrapTransitions_finite M enableFlush

private abbrev esToFsNSA (M : NSA Q T S) : NSA (WrapState Q) T (Option S) :=
  wrapNSA M { st | ∃ q : Q, st = .emptied q } false

private abbrev fsToEsNSA (M : NSA Q T S) : NSA (WrapState Q) T (Option S) :=
  wrapNSA M ∅ true

/-! ### Forward Simulation of `M` Steps on Sentinel-Lifted Tapes -/

private theorem init_step_wrap (M : NSA Q T S) (fs : Set (WrapState Q))
    (enableFlush : Bool) (w : List T) :
    (wrapNSA M fs enableFlush).Reaches₁ ((wrapNSA M fs enableFlush).initConf w)
      ⟨.sim M.initial_state, w, liftLeft (M.initConf w).leftRev,
        liftRight (M.initConf w).right⟩ := by
  rw [reaches₁_iff_exists_action]
  refine ⟨.sym none, [.botMarker], none, w,
    .pushdown (.sim M.initial_state) [some M.start_symbol, none], rfl, rfl, ?_, rfl⟩
  simp [initConf, wrapNSA, wrapTransitions]

private theorem sim_step_forward (M : NSA Q T S) (fs : Set (WrapState Q)) (enableFlush : Bool)
    {c₁ c₂ : M.conf} (hwf : TapeWF c₁.leftRev c₁.right) (hstep : M.Reaches₁ c₁ c₂) :
    (c₂.leftRev = [] ∧ c₂.right = [] ∧
      (wrapNSA M fs enableFlush).Reaches₁
        ⟨.sim c₁.state, c₁.input, liftLeft c₁.leftRev, liftRight c₁.right⟩
        ⟨.emptied c₂.state, c₂.input, [.topMarker], [.sym none, .botMarker]⟩) ∨
    (c₂.right ≠ [] ∧
      (wrapNSA M fs enableFlush).Reaches₁
        ⟨.sim c₁.state, c₁.input, liftLeft c₁.leftRev, liftRight c₁.right⟩
        ⟨.sim c₂.state, c₂.input, liftLeft c₂.leftRev, liftRight c₂.right⟩) := by
  have hwf₂ := step_preserves_tapeWF hwf hstep
  obtain ⟨scanSym, rightRest, a?, w', act, hright, hinp, htr, happ⟩ :=
    reaches₁_iff_exists_action.mp hstep
  rcases hwf with ⟨_, hr_nil⟩ | ⟨hlwf, hnotop, hlast, hcount⟩
  · rw [hr_nil] at hright; cases hright
  · rw [hright] at hnotop hlast hcount
    by_cases hrr : rightRest = []
    · subst hrr
      have hscan : scanSym = .botMarker := by
        cases scanSym with
        | botMarker => rfl
        | sym Z => simp at hlast
      subst hscan
      have hl_right : liftRight c₁.right = [.sym none, .botMarker] := by
        rw [hright]; rfl
      cases act with
      | pushdown next push =>
          cases c₁.leftRev with
          | nil => simp [applyAction] at happ
          | cons hd tl => cases hd <;> simp [applyAction] at happ
      | createStack next init =>
          simp [applyAction] at happ
      | readMove next dir =>
          cases dir with
          | stay =>
              simp [applyAction] at happ
              subst happ
              right
              refine ⟨by simp, ?_⟩
              rw [reaches₁_iff_exists_action]
              refine ⟨.sym none, [.botMarker], a?, w', .readMove (.sim next) .stay,
                hl_right, hinp, ?_, rfl⟩
              left
              exact ⟨.readMove next .stay, htr, rfl⟩
          | down =>
              simp [applyAction] at happ
          | up =>
              cases hlr : c₁.leftRev with
              | nil => rw [hlr] at happ; simp [applyAction] at happ
              | cons prev leftRest =>
                  rw [hlr] at happ
                  cases prev with
                  | topMarker => simp [applyAction] at happ
                  | sym Z =>
                      simp [applyAction] at happ
                      subst happ
                      right
                      refine ⟨by simp, ?_⟩
                      rw [reaches₁_iff_exists_action]
                      refine ⟨.sym none, [.botMarker], a?, w', .readMove (.sim next) .up,
                        hl_right, hinp, ?_, ?_⟩
                      · left; exact ⟨.readMove next .up, htr, rfl⟩
                      · simp [liftLeft, liftTok, applyAction, liftRight]
                  | botMarker =>
                      simp [applyAction] at happ
                      subst happ
                      right
                      refine ⟨by simp, ?_⟩
                      rw [reaches₁_iff_exists_action]
                      refine ⟨.sym none, [.botMarker], a?, w', .readMove (.sim next) .up,
                        hl_right, hinp, ?_, ?_⟩
                      · left; exact ⟨.readMove next .up, htr, rfl⟩
                      · simp [liftLeft, liftTok, applyAction, liftRight]
      | destroyStack next =>
          cases hlr : c₁.leftRev with
          | nil => rw [hlr] at happ; simp [applyAction] at happ
          | cons hd leftRest =>
              rw [hlr] at happ hlwf hcount
              cases hd <;> simp [applyAction] at happ
              subst happ
              cases hlwf with
              | outer =>
                  left
                  refine ⟨rfl, rfl, ?_⟩
                  rw [reaches₁_iff_exists_action]
                  refine ⟨.sym none, [.botMarker], a?, w', .pushdown (.emptied next) [none],
                    hl_right, hinp, ?_, ?_⟩
                  · left; exact ⟨.destroyStack next, htr, rfl⟩
                  · simp [liftLeft, liftTok, applyAction, afterDestroy]
              | cons_nonTop hne _ => exact False.elim (hne rfl)
              | cons_created hlt _ =>
                  simp [isTop, isBot] at hcount
                  omega
    · have hl_right :
          liftRight c₁.right = (liftScanSym scanSym).toToken :: liftRight rightRest := by
        rw [hright, liftRight_cons_of_ne_nil _ hrr, liftTok_toToken]
      have htr' :
          liftInnerAction act ∈
            (wrapNSA M fs enableFlush).transitions (.sim c₁.state) a? (liftScanSym scanSym) := by
        left
        cases scanSym <;> exact ⟨act, htr, rfl⟩
      right
      cases act with
      | pushdown next push =>
          cases hlr : c₁.leftRev with
          | nil => rw [hlr] at happ; simp [applyAction] at happ
          | cons hd leftRest =>
              rw [hlr] at happ
              cases hd <;> cases scanSym <;> simp [applyAction] at happ
              subst happ
              refine ⟨List.append_ne_nil_of_right_ne_nil _ hrr, ?_⟩
              rw [reaches₁_iff_exists_action]
              refine ⟨liftScanSym (.sym _), liftRight rightRest, a?, w',
                liftInnerAction (.pushdown next push), hl_right, hinp, htr', ?_⟩
              simp only [liftLeft, List.map_cons, liftTok, liftScanSym, liftInnerAction,
                applyAction, conf.mk.injEq, Option.some.injEq, true_and]
              rw [liftRight_append_of_ne_nil _ hrr, liftTok_map_sym, List.map_map]
      | readMove next dir =>
          cases dir with
          | stay =>
              simp [applyAction] at happ
              subst happ
              refine ⟨by simp, ?_⟩
              rw [reaches₁_iff_exists_action]
              refine ⟨liftScanSym scanSym, liftRight rightRest, a?, w',
                liftInnerAction (.readMove next .stay), hl_right, hinp, htr', ?_⟩
              simp [liftInnerAction, applyAction, ← liftTok_toToken,
                liftRight_cons_of_ne_nil _ hrr]
          | down =>
              rcases hrr_eq : rightRest with _ | ⟨nextTok, r''⟩
              · exact False.elim (hrr hrr_eq)
              · rw [hrr_eq] at happ hl_right hrr
                simp [applyAction] at happ
                subst happ
                refine ⟨by simp, ?_⟩
                rw [reaches₁_iff_exists_action]
                refine ⟨liftScanSym scanSym, liftRight (nextTok :: r''), a?, w',
                  liftInnerAction (.readMove next .down), hl_right, hinp, htr', ?_⟩
                rcases hlr'_ne : liftRight (nextTok :: r'') with _ | ⟨hd', tl'⟩
                · exact False.elim (liftRight_ne_nil_of_ne_nil hrr hlr'_ne)
                · simp [liftInnerAction, applyAction, ← liftTok_toToken, liftLeft]
          | up =>
              cases hlr : c₁.leftRev with
              | nil => rw [hlr] at happ; simp [applyAction] at happ
              | cons prev leftRest =>
                  rw [hlr] at happ
                  cases prev with
                  | topMarker => simp [applyAction] at happ
                  | sym Z =>
                      simp [applyAction] at happ
                      subst happ
                      refine ⟨by simp, ?_⟩
                      rw [reaches₁_iff_exists_action]
                      refine ⟨liftScanSym scanSym, liftRight rightRest, a?, w',
                        liftInnerAction (.readMove next .up), hl_right, hinp, htr', ?_⟩
                      have hr_eq :
                          StackToken.sym (some Z) :: (liftScanSym scanSym).toToken ::
                            liftRight rightRest =
                            liftRight (.sym Z :: scanSym.toToken :: rightRest) := by
                        rw [← liftTok_toToken, ← liftRight_cons_of_ne_nil _ hrr]
                        rfl
                      simp [liftLeft, liftTok, liftInnerAction, applyAction, hr_eq]
                  | botMarker =>
                      simp [applyAction] at happ
                      subst happ
                      refine ⟨by simp, ?_⟩
                      rw [reaches₁_iff_exists_action]
                      refine ⟨liftScanSym scanSym, liftRight rightRest, a?, w',
                        liftInnerAction (.readMove next .up), hl_right, hinp, htr', ?_⟩
                      have hr_eq :
                          StackToken.botMarker :: (liftScanSym scanSym).toToken ::
                            liftRight rightRest =
                            liftRight (.botMarker :: scanSym.toToken :: rightRest) := by
                        rw [← liftTok_toToken, ← liftRight_cons_of_ne_nil _ hrr]
                        rfl
                      simp [liftLeft, liftTok, liftInnerAction, applyAction, hr_eq]
      | createStack next init =>
          cases scanSym with
          | botMarker => simp [applyAction] at happ
          | sym Z =>
              simp [applyAction] at happ
              subst happ
              refine ⟨by simp, ?_⟩
              rw [reaches₁_iff_exists_action]
              refine ⟨liftScanSym (.sym Z), liftRight rightRest, a?, w',
                liftInnerAction (.createStack next init), hl_right, hinp, htr', ?_⟩
              have hbot_ne : (StackToken.botMarker :: rightRest) ≠ [] := by simp
              simp only [liftLeft, liftScanSym, liftInnerAction, applyAction,
                Option.some.injEq, conf.mk.injEq, true_and]
              refine ⟨rfl, ?_⟩
              rw [liftRight_append_of_ne_nil _ hbot_ne, liftTok_map_sym, List.map_map,
                liftRight_cons_of_ne_nil _ hrr]
              rfl
      | destroyStack next =>
          cases hlr : c₁.leftRev with
          | nil => rw [hlr] at happ; simp [applyAction] at happ
          | cons hd leftRest =>
              rw [hlr] at happ hlwf hcount
              cases hd <;> cases scanSym <;> simp [applyAction] at happ
              subst happ
              cases hlwf with
              | outer =>
                  simp [afterDestroy, TapeWF] at hwf₂
                  rcases hwf₂ with hr₂_nil | ⟨hlwf₂, _⟩
                  · exact False.elim (hrr hr₂_nil)
                  · exact False.elim (hlwf₂.ne_nil rfl)
              | cons_nonTop hne _ => exact False.elim (hne rfl)
              | @cons_created Z l'' _ _ =>
                  refine ⟨by simp [afterDestroy], ?_⟩
                  rw [reaches₁_iff_exists_action]
                  refine ⟨.botMarker, liftRight rightRest, a?, w',
                    liftInnerAction (.destroyStack next), hl_right, hinp, htr', ?_⟩
                  simp [liftLeft, liftTok, liftInnerAction, applyAction, afterDestroy,
                    liftRight_cons_of_ne_nil _ hrr]

private theorem sim_reaches_forward (M : NSA Q T S) (fs : Set (WrapState Q))
    (enableFlush : Bool) {w : List T} {c : M.conf} (h : M.Reaches (M.initConf w) c) :
    (c.leftRev = [] ∧ c.right = [] ∧
      (wrapNSA M fs enableFlush).Reaches ((wrapNSA M fs enableFlush).initConf w)
        ⟨.emptied c.state, c.input, [.topMarker], [.sym none, .botMarker]⟩) ∨
    (c.right ≠ [] ∧
      (wrapNSA M fs enableFlush).Reaches ((wrapNSA M fs enableFlush).initConf w)
        ⟨.sim c.state, c.input, liftLeft c.leftRev, liftRight c.right⟩) := by
  induction h with
  | refl =>
      right
      exact ⟨by simp [initConf], Reaches.single (init_step_wrap M fs enableFlush w)⟩
  | @tail c₁ c₂ hreach₁ hstep ih =>
      rcases ih with ⟨_, hr₁_nil, _⟩ | ⟨_, hW₁⟩
      · obtain ⟨_, _, _, _, _, hr₁_cons, _⟩ := reaches₁_iff_exists_action.mp hstep
        rw [hr₁_nil] at hr₁_cons; cases hr₁_cons
      · have hwf₁ := initConf_reaches_tapeWF hreach₁
        rcases sim_step_forward M fs enableFlush hwf₁ hstep with
          ⟨hl₂, hr₂, hWstep⟩ | ⟨hr₂, hWstep⟩
        · left; exact ⟨hl₂, hr₂, hW₁.tail hWstep⟩
        · right; exact ⟨hr₂, hW₁.tail hWstep⟩

/-! ### Backward Simulation from Sentinel-Lifted Configurations -/

private inductive SimInv (M : NSA Q T S) (w : List T) :
    WrapState Q → List T → List (StackToken (Option S)) → List (StackToken (Option S)) → Prop where
  | init :
      SimInv M w .init w [.topMarker] [.sym none, .botMarker]
  | sim {c : M.conf} :
      M.Reaches (M.initConf w) c →
      c.right ≠ [] →
      SimInv M w (.sim c.state) c.input (liftLeft c.leftRev) (liftRight c.right)
  | emptied {q : Q} {w' : List T} :
      M.Reaches (M.initConf w) ⟨q, w', [], []⟩ →
      SimInv M w (.emptied q) w' [.topMarker] [.sym none, .botMarker]

private theorem sim_step_backward (M : NSA Q T S) (fs : Set (WrapState Q))
    (enableFlush : Bool) (w : List T)
    {c₁' c₂' : (wrapNSA M fs enableFlush).conf}
    (hinv : SimInv M w c₁'.state c₁'.input c₁'.leftRev c₁'.right)
    (hstep : (wrapNSA M fs enableFlush).Reaches₁ c₁' c₂') :
    SimInv M w c₂'.state c₂'.input c₂'.leftRev c₂'.right ∨
      (enableFlush = true ∧ c₂'.state = .flush ∧ c₂'.input = c₁'.input ∧
        c₂'.leftRev = c₁'.leftRev ∧ c₂'.right = c₁'.right ∧
        ∃ q ∈ M.final_states, ∃ l₀ r₀, M.Reaches (M.initConf w) ⟨q, c₁'.input, l₀, r₀⟩) := by
  rcases c₁' with ⟨st₁, w₁, l₁, r₁⟩
  rcases c₂' with ⟨st₂, w₂, l₂, r₂⟩
  dsimp only at hinv ⊢
  obtain ⟨scanSym', rightRest', a?, w', act', hright', hinp', htr', happ'⟩ :=
    reaches₁_iff_exists_action.mp hstep
  dsimp only at hright' hinp' htr' happ'
  rcases hinv with _ | @⟨c, hreach, hc_ne⟩ | @⟨q, w_emp, hreach_emp⟩
  · -- `.init`
    cases a? with
    | some a => simp [wrapNSA, wrapTransitions] at htr'
    | none =>
        cases scanSym' with
        | botMarker => simp [wrapNSA, wrapTransitions] at htr'
        | sym o =>
            cases o with
            | some Z => simp [wrapNSA, wrapTransitions] at htr'
            | none =>
                simp [wrapNSA, wrapTransitions] at htr'
                subst htr'
                simp at hright'
                subst hright'
                simp [applyAction] at happ'
                rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                simp [optToList] at hinp'
                subst hinp'
                left
                exact SimInv.sim (c := M.initConf w) (Reaches.refl _) (by simp [initConf])
  · -- `.sim c.state`
    have hwf := initConf_reaches_tapeWF hreach
    rcases hwf with ⟨_, hr_nil⟩ | ⟨hlwf, hnotop, hlast, hcount⟩
    · exact False.elim (hc_ne hr_nil)
    · rcases htr' with hbase | hflush
      · left
        rcases hc_eq : c.right with _ | ⟨tok, rightRest⟩
        · exact False.elim (hc_ne hc_eq)
        · have htok_notop : tok ≠ .topMarker := hnotop tok (hc_eq ▸ List.mem_cons_self)
          obtain ⟨scanSym, hscan_eq⟩ : ∃ s : StackScanSym S, tok = s.toToken := by
            cases tok with
            | sym Z => exact ⟨.sym Z, rfl⟩
            | botMarker => exact ⟨.botMarker, rfl⟩
            | topMarker => exact False.elim (htok_notop rfl)
          subst hscan_eq
          by_cases hrr : rightRest = []
          · -- Outermost `.botMarker` of `M`
            subst hrr
            have hscan : scanSym = .botMarker := by
              cases scanSym with
              | botMarker => rfl
              | sym Z => rw [hc_eq] at hlast; simp at hlast
            subst hscan
            rw [hc_eq] at hright'
            dsimp [liftRight] at hright'
            have hs' : scanSym' = .sym none :=
              StackScanSym.toToken_injective (List.cons.inj hright').1.symm
            have hrr' : rightRest' = [.botMarker] := (List.cons.inj hright').2.symm
            subst hs' hrr'
            obtain ⟨act, htr_M, hout⟩ := hbase
            cases act with
            | pushdown _ _ => simp [liftOuterBotAction] at hout
            | createStack _ _ => simp [liftOuterBotAction] at hout
            | readMove next dir =>
                cases dir with
                | down => simp [liftOuterBotAction] at hout
                | stay =>
                    simp [liftOuterBotAction] at hout
                    subst hout
                    simp [applyAction] at happ'
                    rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                    have hstep_M : M.Reaches₁ c ⟨next, w', c.leftRev, [.botMarker]⟩ := by
                      rw [reaches₁_iff_exists_action]
                      exact ⟨.botMarker, [], a?, w', .readMove next .stay, hc_eq, hinp', htr_M, rfl⟩
                    exact SimInv.sim (c := ⟨next, w', c.leftRev, [.botMarker]⟩)
                      (hreach.tail hstep_M) (by simp)
                | up =>
                    simp [liftOuterBotAction] at hout
                    subst hout
                    rcases hlr : c.leftRev with _ | ⟨prev, leftRest⟩
                    · rw [hlr] at hlwf; exact False.elim (hlwf.ne_nil rfl)
                    · rw [hlr] at happ'
                      cases prev with
                      | topMarker => simp [liftLeft, liftTok, applyAction] at happ'
                      | sym Z =>
                          simp [liftLeft, liftTok, applyAction] at happ'
                          rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                          have hstep_M : M.Reaches₁ c
                              ⟨next, w', leftRest, [.sym Z, .botMarker]⟩ := by
                            rw [reaches₁_iff_exists_action]
                            refine ⟨.botMarker, [], a?, w', .readMove next .up,
                              hc_eq, hinp', htr_M, ?_⟩
                            simp [hlr, applyAction]
                          exact SimInv.sim (c := ⟨next, w', leftRest, [.sym Z, .botMarker]⟩)
                            (hreach.tail hstep_M) (by simp)
                      | botMarker =>
                          simp [liftLeft, liftTok, applyAction] at happ'
                          rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                          have hstep_M : M.Reaches₁ c
                              ⟨next, w', leftRest, [.botMarker, .botMarker]⟩ := by
                            rw [reaches₁_iff_exists_action]
                            refine ⟨.botMarker, [], a?, w', .readMove next .up,
                              hc_eq, hinp', htr_M, ?_⟩
                            simp [hlr, applyAction]
                          exact SimInv.sim (c := ⟨next, w', leftRest, [.botMarker, .botMarker]⟩)
                            (hreach.tail hstep_M) (by simp)
            | destroyStack next =>
                simp [liftOuterBotAction] at hout
                subst hout
                rcases hlr : c.leftRev with _ | ⟨hd, leftRest⟩
                · rw [hlr] at hlwf; exact False.elim (hlwf.ne_nil rfl)
                · rw [hlr] at happ' hlwf
                  cases hd <;> simp [liftLeft, liftTok, applyAction] at happ'
                  rcases happ' with ⟨rfl, rfl, hl₂_eq, rfl⟩
                  have hstep_M : M.Reaches₁ c (afterDestroy next w' leftRest []) := by
                    rw [reaches₁_iff_exists_action]
                    refine ⟨.botMarker, [], a?, w', .destroyStack next, hc_eq, hinp', htr_M, ?_⟩
                    simp [hlr, applyAction]
                  have hwf₂ := initConf_reaches_tapeWF (hreach.tail hstep_M)
                  cases leftRest with
                  | nil =>
                      simp at hl₂_eq
                      subst hl₂_eq
                      exact SimInv.emptied (hreach.tail hstep_M)
                  | cons p rest' =>
                      simp [afterDestroy] at hwf₂
                      rcases hwf₂ with ⟨_, hnil⟩ | ⟨_, _, hlast₂, _⟩
                      · simp at hnil
                      · simp at hlast₂
                        subst p
                        rw [hlr] at hcount
                        cases hlwf with
                        | cons_nonTop hne _ => exact False.elim (hne rfl)
          · -- Non-outermost cell (`rightRest ≠ []`): `scanSym' = liftScanSym scanSym`!
            rw [hc_eq, liftRight_cons_of_ne_nil _ hrr, liftTok_toToken] at hright'
            have hs' : scanSym' = liftScanSym scanSym :=
              StackScanSym.toToken_injective (List.cons.inj hright').1.symm
            have hrr'_eq : rightRest' = liftRight rightRest := (List.cons.inj hright').2.symm
            subst hs' hrr'_eq
            obtain ⟨act, htr_M, rfl⟩ :
                ∃ act ∈ M.transitions c.state a? scanSym, liftInnerAction act = act' := by
              cases scanSym <;> exact hbase
            cases act with
            | pushdown next push =>
                rcases hlr : c.leftRev with _ | ⟨hd, leftRest⟩
                · rw [hlr] at happ'; simp [liftLeft, liftInnerAction, applyAction] at happ'
                · rw [hlr] at happ'
                  cases hd <;> cases scanSym <;>
                    simp [liftLeft, liftTok, liftScanSym, liftInnerAction, applyAction] at happ'
                  rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                  have hstep_M : M.Reaches₁ c
                      ⟨next, w', .topMarker :: leftRest, push.map .sym ++ rightRest⟩ := by
                    rw [reaches₁_iff_exists_action]
                    refine ⟨.sym _, rightRest, a?, w', .pushdown next push,
                      hc_eq, hinp', htr_M, ?_⟩
                    simp [hlr, applyAction]
                  have hpush_eq :
                      (List.map (StackToken.sym ∘ some) push ++ liftRight rightRest) =
                        liftRight (push.map .sym ++ rightRest) := by
                    rw [liftRight_append_of_ne_nil _ hrr, liftTok_map_sym, List.map_map]
                  rw [hpush_eq]
                  exact SimInv.sim (c := ⟨next, w', .topMarker :: leftRest,
                    push.map .sym ++ rightRest⟩)
                    (hreach.tail hstep_M) (List.append_ne_nil_of_right_ne_nil _ hrr)
            | readMove next dir =>
                cases dir with
                | stay =>
                    simp [liftInnerAction, applyAction] at happ'
                    rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                    rw [← liftTok_toToken, ← liftRight_cons_of_ne_nil _ hrr]
                    have hstep_M : M.Reaches₁ c
                        ⟨next, w', c.leftRev, scanSym.toToken :: rightRest⟩ := by
                      rw [reaches₁_iff_exists_action]
                      exact ⟨scanSym, rightRest, a?, w', .readMove next .stay,
                        hc_eq, hinp', htr_M, rfl⟩
                    exact SimInv.sim (c := ⟨next, w', c.leftRev, scanSym.toToken :: rightRest⟩)
                      (hreach.tail hstep_M) (by simp)
                | down =>
                    rcases hrr_eq : rightRest with _ | ⟨nextTok, r''⟩
                    · exact False.elim (hrr hrr_eq)
                    · rw [hrr_eq] at hrr
                      rcases hlr_rt : liftRight (nextTok :: r'') with _ | ⟨hd', tl'⟩
                      · exact False.elim (liftRight_ne_nil_of_ne_nil hrr hlr_rt)
                      · rw [hrr_eq, hlr_rt] at happ'
                        simp [liftInnerAction, applyAction] at happ'
                        rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                        rw [← liftTok_toToken, ← hlr_rt]
                        have hll : liftTok scanSym.toToken :: liftLeft c.leftRev =
                            liftLeft (scanSym.toToken :: c.leftRev) := rfl
                        rw [hll]
                        have hstep_M : M.Reaches₁ c
                            ⟨next, w', scanSym.toToken :: c.leftRev, nextTok :: r''⟩ := by
                          rw [reaches₁_iff_exists_action]
                          refine ⟨scanSym, nextTok :: r'', a?, w', .readMove next .down,
                            by rw [hc_eq, hrr_eq], hinp', htr_M, rfl⟩
                        exact SimInv.sim
                          (c := ⟨next, w', scanSym.toToken :: c.leftRev, nextTok :: r''⟩)
                          (hreach.tail hstep_M) (by simp)
                | up =>
                    rcases hlr : c.leftRev with _ | ⟨prev, leftRest⟩
                    · rw [hlr] at happ'; simp [liftLeft, liftInnerAction, applyAction] at happ'
                    · rw [hlr] at happ'
                      cases prev with
                      | topMarker => simp [liftLeft, liftTok, liftInnerAction, applyAction] at happ'
                      | sym Z =>
                          simp [liftLeft, liftTok, liftInnerAction, applyAction] at happ'
                          rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                          have hr_eq :
                              StackToken.sym (some Z) :: (liftScanSym scanSym).toToken ::
                                liftRight rightRest =
                                liftRight (.sym Z :: scanSym.toToken :: rightRest) := by
                            rw [← liftTok_toToken, ← liftRight_cons_of_ne_nil _ hrr]
                            rfl
                          rw [hr_eq]
                          have hstep_M : M.Reaches₁ c
                              ⟨next, w', leftRest, .sym Z :: scanSym.toToken :: rightRest⟩ := by
                            rw [reaches₁_iff_exists_action]
                            refine ⟨scanSym, rightRest, a?, w', .readMove next .up,
                              hc_eq, hinp', htr_M, ?_⟩
                            simp [hlr, applyAction]
                          exact SimInv.sim
                            (c := ⟨next, w', leftRest, .sym Z :: scanSym.toToken :: rightRest⟩)
                            (hreach.tail hstep_M) (by simp)
                      | botMarker =>
                          simp [liftLeft, liftTok, liftInnerAction, applyAction] at happ'
                          rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                          have hr_eq :
                              StackToken.botMarker :: (liftScanSym scanSym).toToken ::
                                liftRight rightRest =
                                liftRight (.botMarker :: scanSym.toToken :: rightRest) := by
                            rw [← liftTok_toToken, ← liftRight_cons_of_ne_nil _ hrr]
                            rfl
                          rw [hr_eq]
                          have hstep_M : M.Reaches₁ c
                              ⟨next, w', leftRest, .botMarker :: scanSym.toToken :: rightRest⟩ := by
                            rw [reaches₁_iff_exists_action]
                            refine ⟨scanSym, rightRest, a?, w', .readMove next .up,
                              hc_eq, hinp', htr_M, ?_⟩
                            simp [hlr, applyAction]
                          exact SimInv.sim
                            (c := ⟨next, w', leftRest, .botMarker :: scanSym.toToken :: rightRest⟩)
                            (hreach.tail hstep_M) (by simp)
            | createStack next init =>
                cases scanSym with
                | botMarker => simp [liftScanSym, liftInnerAction, applyAction] at happ'
                | sym Z =>
                    simp [liftScanSym, liftInnerAction, applyAction] at happ'
                    rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                    have hbot_ne : (StackToken.botMarker :: rightRest) ≠ [] := by simp
                    have hr_eq :
                        (List.map (StackToken.sym ∘ some) init ++
                          .botMarker :: liftRight rightRest) =
                          liftRight (init.map .sym ++ .botMarker :: rightRest) := by
                      rw [liftRight_append_of_ne_nil _ hbot_ne, liftTok_map_sym,
                        List.map_map, liftRight_cons_of_ne_nil _ hrr]
                      rfl
                    have hl_eq :
                        (.topMarker :: .sym (some Z) :: liftLeft c.leftRev) =
                          liftLeft (.topMarker :: .sym Z :: c.leftRev) := rfl
                    rw [hr_eq, hl_eq]
                    have hstep_M : M.Reaches₁ c
                        ⟨next, w', .topMarker :: .sym Z :: c.leftRev,
                          init.map .sym ++ .botMarker :: rightRest⟩ := by
                      rw [reaches₁_iff_exists_action]
                      exact ⟨.sym Z, rightRest, a?, w', .createStack next init,
                        hc_eq, hinp', htr_M, rfl⟩
                    exact SimInv.sim
                      (c := ⟨next, w', .topMarker :: .sym Z :: c.leftRev,
                        init.map .sym ++ .botMarker :: rightRest⟩)
                      (hreach.tail hstep_M) (by simp)
            | destroyStack next =>
                rcases hlr : c.leftRev with _ | ⟨hd, leftRest⟩
                · rw [hlr] at happ'; simp [liftLeft, liftInnerAction, applyAction] at happ'
                · rw [hlr] at happ' hlwf
                  cases hd <;> cases scanSym <;>
                    simp [liftLeft, liftTok, liftScanSym, liftInnerAction, applyAction] at happ'
                  cases hlwf with
                  | outer =>
                      have hstep_M : M.Reaches₁ c (afterDestroy next w' [] rightRest) := by
                        rw [reaches₁_iff_exists_action]
                        refine ⟨.botMarker, rightRest, a?, w', .destroyStack next,
                          hc_eq, hinp', htr_M, ?_⟩
                        simp [hlr, applyAction]
                      have hwf₂ := initConf_reaches_tapeWF (hreach.tail hstep_M)
                      simp [afterDestroy, TapeWF] at hwf₂
                      rcases hwf₂ with hr₂_nil | ⟨hlwf₂, _⟩
                      · exact False.elim (hrr hr₂_nil)
                      · exact False.elim (hlwf₂.ne_nil rfl)
                  | cons_nonTop hne _ => exact False.elim (hne rfl)
                  | @cons_created Z l'' _ _ =>
                      simp [afterDestroy] at happ'
                      rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
                      have hstep_M : M.Reaches₁ c
                          ⟨next, w', l'', .sym Z :: rightRest⟩ := by
                        rw [reaches₁_iff_exists_action]
                        refine ⟨.botMarker, rightRest, a?, w', .destroyStack next,
                          hc_eq, hinp', htr_M, ?_⟩
                        simp [hlr, applyAction, afterDestroy]
                      simpa [liftLeft, liftTok, liftRight_cons_of_ne_nil _ hrr] using
                        SimInv.sim (c := ⟨next, w', l'', .sym Z :: rightRest⟩)
                          (hreach.tail hstep_M) (by simp)
      · split_ifs at hflush with hcond
        · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
          rcases hcond with ⟨hen, rfl⟩
          rcases hflush with ⟨hqf, rfl⟩
          simp [applyAction, ← hright'] at happ'
          rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
          simp [optToList] at hinp'
          subst hinp'
          right
          refine ⟨hen, rfl, rfl, rfl, rfl, c.state, hqf, c.leftRev, c.right, ?_⟩
          rcases c with ⟨qc, wc, lc, rc⟩
          exact hreach
        · exact False.elim hflush
  · -- `.emptied q`
    dsimp only [wrapNSA, wrapTransitions] at htr'
    split_ifs at htr' with hcond
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨hen, rfl⟩
      rcases htr' with ⟨hqf, rfl⟩
      simp [applyAction, ← hright'] at happ'
      rcases happ' with ⟨rfl, rfl, rfl, rfl⟩
      simp [optToList] at hinp'
      subst hinp'
      right
      exact ⟨hen, rfl, rfl, rfl, rfl, q, hqf, [], [], hreach_emp⟩
    · exact False.elim htr'

/-! ### Direction 1: Empty-Stack ⊆ Final-State -/

public theorem NSA_ES_subset_FS (M : NSA Q T S) :
    ∃ (Q' S' : Type) (_ : Fintype Q') (_ : Fintype S'),
      ∃ M' : NSA Q' T S', M'.acceptsByFinalState = M.acceptsByEmptyStack := by
  refine ⟨WrapState Q, Option S, inferInstance, inferInstance, esToFsNSA M, ?_⟩
  ext w
  constructor
  · rintro ⟨st, hfinal, l, r, hreach⟩
    obtain ⟨q, rfl⟩ := hfinal
    have hinv : ∀ {c : (esToFsNSA M).conf},
        (esToFsNSA M).Reaches ((esToFsNSA M).initConf w) c →
        SimInv M w c.state c.input c.leftRev c.right := by
      intro c hc
      induction hc with
      | refl => exact SimInv.init
      | tail _ hstep ih =>
          rcases sim_step_backward M _ false w ih hstep with hnext | ⟨hfalse, _⟩
          · exact hnext
          · cases hfalse
    have hfin := hinv hreach
    cases hfin with
    | emptied hM => exact ⟨q, hM⟩
  · rintro ⟨q, hM⟩
    rcases sim_reaches_forward M _ false hM with ⟨_, _, hW⟩ | ⟨hr_ne, _⟩
    · exact ⟨.emptied q, ⟨q, rfl⟩, [.topMarker], [.sym none, .botMarker], hW⟩
    · exact False.elim (hr_ne rfl)

/-! ### Direction 2: Final-State ⊆ Empty-Stack -/

private theorem flush_erases_all (M : NSA Q T S) (w' : List T)
    (l r : List (StackToken (Option S))) (hwf : TapeWF l r) :
    (fsToEsNSA M).Reaches ⟨.flush, w', l, r⟩ ⟨.flush, w', [], []⟩ := by
  have hmain : ∀ (m : ℕ) (l r : List (StackToken (Option S))),
      2 * (l.length + r.length) + l.length ≤ m →
      TapeWF l r →
      (fsToEsNSA M).Reaches ⟨.flush, w', l, r⟩ ⟨.flush, w', [], []⟩ := by
    intro m
    induction m with
    | zero =>
        intro l r hle _
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl hr
        exact Reaches.refl _
    | succ m ih =>
        intro l r hle hwf
        rcases hwf with ⟨rfl, rfl⟩ | ⟨hlwf, hnotop, hlast, hcount⟩
        · exact Reaches.refl _
        · rcases r with _ | ⟨tok, rightRest⟩
          · simp at hlast
          · have htok_ne : tok ≠ .topMarker := hnotop tok List.mem_cons_self
            rcases l with _ | ⟨prev, leftRest⟩
            · exact False.elim (hlwf.ne_nil rfl)
            · cases prev with
              | topMarker =>
                  cases tok with
                  | topMarker => exact False.elim (htok_ne rfl)
                  | sym o =>
                      have hstep : (fsToEsNSA M).Reaches₁
                          ⟨.flush, w', .topMarker :: leftRest, .sym o :: rightRest⟩
                          ⟨.flush, w', .topMarker :: leftRest, rightRest⟩ := by
                        rw [reaches₁_iff_exists_action]
                        refine ⟨.sym o, rightRest, none, w', .pushdown .flush [], rfl, rfl, ?_, rfl⟩
                        simp [fsToEsNSA, wrapNSA, wrapTransitions]
                      have hwf' := step_preserves_tapeWF
                        (Or.inr ⟨hlwf, hnotop, hlast, hcount⟩) hstep
                      exact (Reaches.single hstep).trans
                        (ih (.topMarker :: leftRest) rightRest (by simp at hle ⊢; omega) hwf')
                  | botMarker =>
                      have hstep : (fsToEsNSA M).Reaches₁
                          ⟨.flush, w', .topMarker :: leftRest, .botMarker :: rightRest⟩
                          (afterDestroy .flush w' leftRest rightRest) := by
                        rw [reaches₁_iff_exists_action]
                        refine ⟨.botMarker, rightRest, none, w', .destroyStack .flush,
                          rfl, rfl, ?_, rfl⟩
                        simp [fsToEsNSA, wrapNSA, wrapTransitions]
                      have hwf' := step_preserves_tapeWF
                        (Or.inr ⟨hlwf, hnotop, hlast, hcount⟩) hstep
                      cases leftRest with
                      | nil =>
                          simp [afterDestroy] at hstep hwf' ⊢
                          exact (Reaches.single hstep).trans
                            (ih [] rightRest (by simp at hle ⊢; omega) hwf')
                      | cons p l'' =>
                          simp [afterDestroy] at hstep hwf' ⊢
                          exact (Reaches.single hstep).trans
                            (ih l'' (p :: rightRest) (by simp at hle ⊢; omega) hwf')
              | sym o =>
                  obtain ⟨scanSym, rfl⟩ : ∃ s : StackScanSym (Option S), tok = s.toToken := by
                    cases tok with
                    | sym x => exact ⟨.sym x, rfl⟩
                    | botMarker => exact ⟨.botMarker, rfl⟩
                    | topMarker => exact False.elim (htok_ne rfl)
                  have hstep : (fsToEsNSA M).Reaches₁
                      ⟨.flush, w', .sym o :: leftRest, scanSym.toToken :: rightRest⟩
                      ⟨.flush, w', leftRest, .sym o :: scanSym.toToken :: rightRest⟩ := by
                    rw [reaches₁_iff_exists_action]
                    refine ⟨scanSym, rightRest, none, w', .readMove .flush .up, rfl, rfl, ?_, rfl⟩
                    cases scanSym <;> simp [fsToEsNSA, wrapNSA, wrapTransitions]
                  have hwf' := step_preserves_tapeWF
                    (Or.inr ⟨hlwf, hnotop, hlast, hcount⟩) hstep
                  exact (Reaches.single hstep).trans
                    (ih leftRest (.sym o :: scanSym.toToken :: rightRest)
                      (by simp at hle ⊢; omega) hwf')
              | botMarker =>
                  obtain ⟨scanSym, rfl⟩ : ∃ s : StackScanSym (Option S), tok = s.toToken := by
                    cases tok with
                    | sym x => exact ⟨.sym x, rfl⟩
                    | botMarker => exact ⟨.botMarker, rfl⟩
                    | topMarker => exact False.elim (htok_ne rfl)
                  have hstep : (fsToEsNSA M).Reaches₁
                      ⟨.flush, w', .botMarker :: leftRest, scanSym.toToken :: rightRest⟩
                      ⟨.flush, w', leftRest, .botMarker :: scanSym.toToken :: rightRest⟩ := by
                    rw [reaches₁_iff_exists_action]
                    refine ⟨scanSym, rightRest, none, w', .readMove .flush .up, rfl, rfl, ?_, rfl⟩
                    cases scanSym <;> simp [fsToEsNSA, wrapNSA, wrapTransitions]
                  have hwf' := step_preserves_tapeWF
                    (Or.inr ⟨hlwf, hnotop, hlast, hcount⟩) hstep
                  exact (Reaches.single hstep).trans
                    (ih leftRest (.botMarker :: scanSym.toToken :: rightRest)
                      (by simp at hle ⊢; omega) hwf')
  exact hmain (2 * (l.length + r.length) + l.length) l r le_rfl hwf

private theorem flush_applyAction_state (M : NSA Q T S)
    {act : NSAAction (WrapState Q) (Option S)} {w' : List T}
    {l : List (StackToken (Option S))} {s : StackScanSym (Option S)}
    {r : List (StackToken (Option S))} {c₂ : (fsToEsNSA M).conf}
    (htr : act ∈ (fsToEsNSA M).transitions .flush none s)
    (happ : applyAction act w' l s r = some c₂) :
    c₂.state = .flush := by
  have hact : act = .pushdown .flush [] ∨ act = .readMove .flush .up ∨
      act = .destroyStack .flush := by
    cases s with
    | sym o =>
        simp [fsToEsNSA, wrapNSA, wrapTransitions] at htr
        rcases htr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    | botMarker =>
        simp [fsToEsNSA, wrapNSA, wrapTransitions] at htr
        rcases htr with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
  rcases hact with rfl | rfl | rfl
  · rcases l with _ | ⟨hd, tl⟩
    · simp [applyAction] at happ
    · cases hd <;> cases s <;> simp [applyAction] at happ
      subst happ; rfl
  · rcases l with _ | ⟨hd, tl⟩
    · simp [applyAction] at happ
    · cases hd <;> simp [applyAction] at happ
      all_goals subst happ; rfl
  · rcases l with _ | ⟨hd, tl⟩
    · simp [applyAction] at happ
    · cases hd <;> cases s <;> simp [applyAction] at happ
      subst happ
      cases tl <;> rfl

private def FlushRunInv (M : NSA Q T S) (w : List T) (c : (fsToEsNSA M).conf) : Prop :=
  SimInv M w c.state c.input c.leftRev c.right ∨
    (c.state = .flush ∧ ∃ q ∈ M.final_states, ∃ l₀ r₀,
      M.Reaches (M.initConf w) ⟨q, c.input, l₀, r₀⟩)

private theorem simInv_right_ne_nil (M : NSA Q T S) (w : List T)
    {st : WrapState Q} {w' : List T} {l r : List (StackToken (Option S))}
    (h : SimInv M w st w' l r) : r ≠ [] := by
  cases h with
  | init => simp
  | sim _ hne => exact liftRight_ne_nil_of_ne_nil hne
  | emptied _ => simp

public theorem NSA_FS_subset_ES (M : NSA Q T S) :
    ∃ (Q' S' : Type) (_ : Fintype Q') (_ : Fintype S'),
      ∃ M' : NSA Q' T S', M'.acceptsByEmptyStack = M.acceptsByFinalState := by
  refine ⟨WrapState Q, Option S, inferInstance, inferInstance, fsToEsNSA M, ?_⟩
  ext w
  constructor
  · rintro ⟨st, hreach⟩
    have hinv_all : ∀ {c : (fsToEsNSA M).conf},
        (fsToEsNSA M).Reaches ((fsToEsNSA M).initConf w) c →
        FlushRunInv M w c := by
      intro c hc
      induction hc with
      | refl => left; exact SimInv.init
      | @tail c₁ c₂ _ hstep ih =>
          rcases ih with hsim | ⟨hst, q, hqf, l₀, r₀, hM⟩
          · rcases sim_step_backward M _ true w hsim hstep with
              hsim₂ | ⟨_, hst₂, hw₂, _, _, q, hqf, l₀, r₀, hM⟩
            · left; exact hsim₂
            · right; exact ⟨hst₂, q, hqf, l₀, r₀, hw₂ ▸ hM⟩
          · obtain ⟨scanSym', rightRest', a?, w', act', _, hinp', htr', happ'⟩ :=
              reaches₁_iff_exists_action.mp hstep
            rw [hst] at htr'
            have hw_eq := applyAction_input happ'
            cases a? with
            | some a => simp [fsToEsNSA, wrapNSA, wrapTransitions] at htr'
            | none =>
                simp [optToList] at hinp'
                have hinp_eq : c₂.input = c₁.input := hw_eq.trans hinp'.symm
                have hst₂ : c₂.state = .flush := flush_applyAction_state M htr' happ'
                right
                exact ⟨hst₂, q, hqf, l₀, r₀, hinp_eq ▸ hM⟩
    rcases hinv_all hreach with hsim | ⟨_, q, hqf, l₀, r₀, hM⟩
    · exact False.elim (simInv_right_ne_nil M w hsim rfl)
    · exact ⟨q, hqf, l₀, r₀, hM⟩
  · rintro ⟨q, hqf, l, r, hM⟩
    rcases sim_reaches_forward M ∅ true hM with ⟨_, _, hW⟩ | ⟨hr_ne, hW⟩
    · have hjump : (fsToEsNSA M).Reaches₁
          ⟨.emptied q, [], [.topMarker], [.sym none, .botMarker]⟩
          ⟨.flush, [], [.topMarker], [.sym none, .botMarker]⟩ := by
        rw [reaches₁_iff_exists_action]
        refine ⟨.sym none, [.botMarker], none, [], .readMove .flush .stay, rfl, rfl, ?_, rfl⟩
        simp [fsToEsNSA, wrapNSA, wrapTransitions, hqf]
      have hreach_flush := hW.tail hjump
      have hwf := initConf_reaches_tapeWF hreach_flush
      exact ⟨.flush, hreach_flush.trans (flush_erases_all M [] _ _ hwf)⟩
    · have hwf_W := initConf_reaches_tapeWF (M := fsToEsNSA M) hW
      rcases hlr_eq : liftRight r with _ | ⟨tok', rightRest'⟩
      · exact False.elim (liftRight_ne_nil_of_ne_nil hr_ne hlr_eq)
      · have hnotop' : tok' ≠ .topMarker := by
          rcases hwf_W with ⟨_, hnil⟩ | ⟨_, hnt, _⟩
          · dsimp at hnil; rw [hnil] at hlr_eq; cases hlr_eq
          · exact hnt tok' (hlr_eq ▸ List.mem_cons_self)
        obtain ⟨scanSym', rfl⟩ : ∃ s : StackScanSym (Option S), tok' = s.toToken := by
          cases tok' with
          | sym o => exact ⟨.sym o, rfl⟩
          | botMarker => exact ⟨.botMarker, rfl⟩
          | topMarker => exact False.elim (hnotop' rfl)
        have hjump : (fsToEsNSA M).Reaches₁
            ⟨.sim q, [], liftLeft l, liftRight r⟩
            ⟨.flush, [], liftLeft l, liftRight r⟩ := by
          rw [reaches₁_iff_exists_action]
          refine ⟨scanSym', rightRest', none, [], .readMove .flush .stay, hlr_eq, rfl, ?_, ?_⟩
          · right; simp [hqf]
          · simp [applyAction, hlr_eq]
        have hreach_flush := hW.tail hjump
        exact ⟨.flush, hreach_flush.trans (flush_erases_all M [] _ _ hwf_W)⟩

end AcceptanceEquivalence

/-! ### Class-Level Acceptance Equivalence Theorems -/

variable {T : Type} [Fintype T]

/-- A language is accepted by some NSA via final-state acceptance iff it is accepted by
some NSA via empty-stack acceptance. -/
public theorem is_NSA_finalState_iff_is_NSA_emptyStack {L : Language T} :
    is_NSA_finalState L ↔ is_NSA_emptyStack L := by
  constructor
  · rintro ⟨Q, S, _, _, M, rfl⟩
    exact NSA_FS_subset_ES M
  · rintro ⟨Q, S, _, _, M, rfl⟩
    exact NSA_ES_subset_FS M

@[simp]
public theorem is_NSA_finalState_iff_is_NSA {L : Language T} :
    is_NSA_finalState L ↔ is_NSA L :=
  is_NSA_finalState_iff_is_NSA_emptyStack

/-- The class of languages accepted by NSAs via final-state acceptance equals the class
accepted via empty-stack acceptance. -/
public theorem NSA_FinalStateClass_eq_EmptyStackClass :
    (NSA.FinalStateClass : Set (Language T)) = NSA.EmptyStackClass := by
  ext L
  exact is_NSA_finalState_iff_is_NSA

/-- `NSA.FinalStateClass = NSA.Class`. -/
public theorem NSA_FinalStateClass_eq_Class :
    (NSA.FinalStateClass : Set (Language T)) = NSA.Class :=
  NSA_FinalStateClass_eq_EmptyStackClass

end NSA

export NSA (is_NSA_finalState_iff_is_NSA_emptyStack is_NSA_finalState_iff_is_NSA
  NSA_FinalStateClass_eq_EmptyStackClass NSA_FinalStateClass_eq_Class)
