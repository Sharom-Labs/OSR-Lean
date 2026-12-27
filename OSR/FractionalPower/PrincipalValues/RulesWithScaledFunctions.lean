module

public import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
public import OSR.FractionalPower.PrincipalValues.ScaledFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Weights for function variables

A function variable such as `u(x)` cannot be multiplied by a number the way a parameter can.  `r.withFactors L` is the rule `r` with `c * u(…)`
in place of `u(…)`, for new parameters `c`.  The old theorem of `r` gives that of `r.withFactors L`, because it holds for every reading of `u`
(`holdsOffAllCutsWithHeads_withFactors`).  The new statement of `r.withFactors L` gives that of `r`, with 1 for every new parameter
(`holdsForAllExponentsWithHeads_of_withFactors`).  In between, the new parameters can have weights.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- The rule with a new parameter in front of every function in the list. -/
def _root_.OSR.Calculus.CalculusRule.withFactors (L : List (String × String)) (r : CalculusRule) : CalculusRule :=
  { r with
    body := r.body.withFactors L
    result := r.result.withFactors L
    conditions := r.conditions.map (Condition.withFactors L)
    integrals := r.integrals.map fun i => (i.1, i.2.withFactors L)
    substs := r.substs.map fun i => (i.1, i.2.withFactors L)
    excluded := r.excluded.map (Expr.withFactors L)
    offCutComplex := r.offCutComplex.map (Expr.withFactors L) }

/-- The new parameters occur nowhere in the rule; `by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canHaveFactors (L : List (String × String)) (r : CalculusRule) : Bool :=
  let S := L.map (·.2)
  (match r.shape with
    | .antideriv | .antiderivRec | .antiderivSubst => true
    | _ => false) && r.varyingVariables.all (fun n => !S.contains n) && r.body.isFreeOf S && r.result.isFreeOf S &&
    r.conditions.all (Condition.isFreeOf S) && r.integrals.all (fun i => i.2.isFreeOf S) && r.substs.all (fun i => i.2.isFreeOf S) &&
    r.excluded.all (Expr.isFreeOf S) && r.offCutComplex.all (Expr.isFreeOf S)

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)

/-- `CalculusRule.HoldsOnDomain` for one assignment that satisfies the conditions, for rules with an antiderivative. -/
def _root_.OSR.Calculus.CalculusRule.HoldsAt (r : CalculusRule) (D : (String → 𝕜) → Expr → Prop) (F : Expr) (env : String → 𝕜) : Prop :=
  ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
    match r.shape with
    | .antideriv => (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers I P (Function.update env r.x v) r.result) (evalWithPowers I P (Function.update env r.x t) F) t
    | .antiderivRec => (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) i.2) ∧ ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env r.x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, D (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
              (evalWithPowers I P (Function.update env r.x t) F) t
    | .antiderivSubst => (∀ i ∈ r.integrals, (∀ᶠ v in 𝓝 t, ∀ g, r.substs.lookup i.1 = some g → D (Function.update env r.x v) g) ∧
          ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers I P env r.substs r.x i.1 t), D (Function.update env r.x u) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜, (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
            (evalWithPowers I P (Function.update env r.x (substitutedValueAtWithPowers I P env r.substs r.x i.1 t)) i.2)
            (substitutedValueAtWithPowers I P env r.substs r.x i.1 t)) →
          (∀ᶠ v in 𝓝 t, D (assignmentWithSubstitutedIntegralValuesWithPowers I P env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result) ∧
            HasDerivAt (fun v => evalWithPowers I P
                (assignmentWithSubstitutedIntegralValuesWithPowers I P env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result)
              (evalWithPowers I P (Function.update env r.x t) F) t
    | _ => True

/-- `CalculusRule.HoldsOnDomainOffBranchCuts` for one assignment that satisfies the conditions. -/
def _root_.OSR.Calculus.CalculusRule.HoldsOffBranchCutsAt (r : CalculusRule) (D : (String → 𝕜) → Expr → Prop) (es : List Expr)
    (env : String → 𝕜) : Prop :=
  (es ≠ [] → ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body) →
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, D (Function.update env r.x v) (undefinedOnBranchCutsOf r.body es)) ∧
  (∀ t : 𝕜, (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) (undefinedOnBranchCutsOf r.body es)) →
    ∀ e ∈ r.excluded, ∀ᶠ v in 𝓝[≠] t, D (Function.update env r.x v) e ∧ evalWithPowers I P (Function.update env r.x v) e ≠ 0) ∧
  r.HoldsAt I P D (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded) env

variable {I P}

theorem holdsOnDomainOffBranchCuts_iff_forall {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {es : List Expr} (hs : r.shape = .antideriv ∨ r.shape = .antiderivRec ∨ r.shape = .antiderivSubst) :
    r.HoldsOnDomainOffBranchCuts I P D C es ↔ ∀ env, (∀ c ∈ r.conditions, C env c) → r.HoldsOffBranchCutsAt I P D es env := by
  have main : ∀ F, r.HoldsOnDomain I P D C F ↔ ∀ env, (∀ c ∈ r.conditions, C env c) → r.HoldsAt I P D F env := fun F => by
    unfold CalculusRule.HoldsOnDomain CalculusRule.HoldsAt
    rcases hs with hs | hs | hs <;> rw [hs]
  unfold CalculusRule.HoldsOnDomainOffBranchCuts CalculusRule.HoldsOffBranchCutsAt
  rw [main]
  exact ⟨fun h env hc => ⟨fun he => h.1 he env hc, h.2.1 env hc, h.2.2 env hc⟩,
    fun h => ⟨fun he env hc => (h env hc).1 he, fun env hc => (h env hc).2.1, fun env hc => (h env hc).2.2⟩⟩

end

theorem lookup_map_snd (f : Expr → Expr) (n : String) : ∀ l : List (String × Expr),
    (l.map fun i => (i.1, f i.2)).lookup n = (l.lookup n).map f
  | [] => rfl
  | (k, e) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    cases n == k with
    | true => rfl
    | false => exact lookup_map_snd f n l

theorem withFactors_undefinedOnBranchCutsOf (L : List (String × String)) (F : Expr) : ∀ es : List Expr,
    (undefinedOnBranchCutsOf F es).withFactors L = undefinedOnBranchCutsOf (F.withFactors L) (es.map (Expr.withFactors L))
  | [] => rfl
  | e :: es => by simp only [undefinedOnBranchCutsOf, Expr.withFactors, List.map_cons, withFactors_undefinedOnBranchCutsOf L F es]

theorem withFactors_undefinedAtZerosOf (L : List (String × String)) (F : Expr) : ∀ es : List Expr,
    (undefinedAtZerosOf F es).withFactors L = undefinedAtZerosOf (F.withFactors L) (es.map (Expr.withFactors L))
  | [] => rfl
  | e :: es => by simp only [undefinedAtZerosOf, Expr.withFactors, List.map_cons, withFactors_undefinedAtZerosOf L F es]

theorem isFreeOf_undefinedOnBranchCutsOf {S : List String} {F : Expr} (hF : F.isFreeOf S = true) : ∀ {es : List Expr},
    es.all (Expr.isFreeOf S) = true → (undefinedOnBranchCutsOf F es).isFreeOf S = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedOnBranchCutsOf, Expr.isFreeOf, h.1, isFreeOf_undefinedOnBranchCutsOf hF h.2]

theorem isFreeOf_undefinedAtZerosOf {S : List String} {F : Expr} (hF : F.isFreeOf S = true) : ∀ {es : List Expr},
    es.all (Expr.isFreeOf S) = true → (undefinedAtZerosOf F es).isFreeOf S = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedAtZerosOf, Expr.isFreeOf, h.1, isFreeOf_undefinedAtZerosOf hF h.2]

section

variable {E : HeadInterpretation ℂ} {κ : String → ℂ} {L : List (String × String)}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E
local notation "J'" => FieldInterpretation.complex.withHeadInterpretation (HeadInterpretation.scaleFunctions E κ)
local notation "Q'" => PowerExtension.complexWithHeads (HeadInterpretation.scaleFunctions E κ)

theorem condition_withFactors {ρ ρ' : String → ℂ} (hρ : GivesFactors κ L ρ ρ') : ∀ {c : Condition}, c.isFreeOf (L.map (·.2)) = true →
    (ConditionHoldsWithPowers J' Q' ρ c = ConditionHoldsWithPowers J Q ρ' (c.withFactors L)) ∧
    (ConditionHoldsWithPrincipalValues J' Q' .complex ρ c = ConditionHoldsWithPrincipalValues J Q .complex ρ' (c.withFactors L))
  | .or c d, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨c1, c2⟩ := condition_withFactors hρ h1
    obtain ⟨d1, d2⟩ := condition_withFactors hρ h2
    simp only [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, Condition.withFactors, c1, c2, d1, d2, and_self]
  | .ne a b, h | .gt a b, h | .eq a b, h | .ge a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have a1 := (sameReading_and_sameBodies E κ a h1 ρ ρ' hρ).1
    have b1 := (sameReading_and_sameBodies E κ b h2 ρ ρ' hρ).1
    constructor <;> simp only [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, Condition.withFactors, a1.value, b1.value,
      a1.defined, b1.defined, a1.hasValue [] (by simp), b1.hasValue [] (by simp)] <;> rfl
  | .int a, h | .nint a, h | .rat a, h | .nrat a, h | .defined a, h => by
    have a1 := (sameReading_and_sameBodies E κ a h ρ ρ' hρ).1
    constructor <;> simp only [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, Condition.withFactors, a1.value,
      a1.defined, a1.hasValue [] (by simp)] <;> rfl
  | .pred s x b a, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h1
    have a1 := (sameReading_and_sameBodies E κ a h2 ρ ρ' hρ).1
    have b1 := (sameReading_and_sameBodies E κ b h1 ρ ρ' hρ).2 x fun q hq he => by
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h0
      exact h0 (List.mem_map.2 ⟨q, hq, he⟩)
    constructor <;> simp only [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, Condition.withFactors, a1.arguments,
      a1.definedArguments, a1.haveValues [] (by simp), b1.somewhereWithPowers, b1.functionsWithPowers,
      b1.somewhereOffCuts, b1.functionsOffCuts] <;> rfl

/-- The statement for one assignment, for scaled functions and for the rule with factors. -/
theorem holdsOffBranchCutsAt_withFactors {r : CalculusRule} (hr : r.canHaveFactors L = true) {ρ ρ' : String → ℂ} (hρ : GivesFactors κ L ρ ρ')
    {D' D : (String → ℂ) → Expr → Prop}
    (hD : ∀ σ σ', GivesFactors κ L σ σ' → ∀ e : Expr, e.isFreeOf (L.map (·.2)) = true → D' σ e = D σ' (e.withFactors L)) :
    r.HoldsOffBranchCutsAt J' Q' D' r.offCutComplex ρ ↔
      (r.withFactors L).HoldsOffBranchCutsAt J Q D (r.withFactors L).offCutComplex ρ' := by
  simp only [CalculusRule.canHaveFactors, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hV⟩, hF⟩, hG⟩, -⟩, hI⟩, hsub⟩, hex⟩, hcut⟩ := hr
  have hV : ∀ n ∈ r.varyingVariables, ∀ q ∈ L, q.2 ≠ n := fun n hn q hq he => by
    have := List.all_eq_true.1 hV n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (List.mem_map.2 ⟨q, hq, he⟩)
  have hx := hV r.x List.mem_cons_self
  have hu := fun v => hρ.update hx v
  have ev : ∀ {σ σ'}, GivesFactors κ L σ σ' → ∀ e : Expr, e.isFreeOf (L.map (·.2)) = true →
      evalWithPowers J' Q' σ e = evalWithPowers J Q σ' (e.withFactors L) := fun h e he => (sameReading_and_sameBodies E κ e he _ _ h).1.value
  have hB := isFreeOf_undefinedOnBranchCutsOf hF hcut
  have hR := isFreeOf_undefinedAtZerosOf hB hex
  have holes : (r.withFactors L).integrals.map (·.1) = r.integrals.map (·.1) := by
    simp [CalculusRule.withFactors, Function.comp_def]
  have hval : ∀ n t, substitutedValueAtWithPowers J' Q' ρ r.substs r.x n t =
      substitutedValueAtWithPowers J Q ρ' (r.withFactors L).substs r.x n t := fun n t => by
    simp only [substitutedValueAtWithPowers, CalculusRule.withFactors, lookup_map_snd]
    cases h : r.substs.lookup n with
    | none => rfl
    | some g => exact ev (hu t) g (List.all_eq_true.1 hsub _ (pair_mem_of_lookup_eq_some h))
  -- the assignments with the values of the residual integrals
  have hole : ∀ (w : String → ℂ) (v : ℂ), GivesFactors κ L
      (Function.update (fun n => if n ∈ r.integrals.map (·.1) then w n else ρ n) r.x v)
      (Function.update (fun n => if n ∈ r.integrals.map (·.1) then w n else ρ' n) r.x v) := fun w v =>
    GivesFactors.update ⟨fun n hn => by simp only [hρ.other n hn], fun f c hc => by
      have hm : c ∉ r.integrals.map (·.1) := fun hm => hV c (List.mem_cons_of_mem _ hm) (f, c) (pair_mem_of_lookup_eq_some hc) rfl
      simp only [hm, ite_false]
      exact hρ.factor f c hc, hρ.one⟩ hx v
  have hI : ∀ i ∈ r.integrals, i.2.isFreeOf (L.map (·.2)) = true := List.all_eq_true.1 hI
  unfold CalculusRule.HoldsOffBranchCutsAt
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [CalculusRule.withFactors, ne_eq, List.map_eq_nil_iff, ← withFactors_undefinedOnBranchCutsOf, hD _ _ (hu _) _ hF, hD _ _ (hu _) _ hB]
  · simp only [CalculusRule.withFactors, ← withFactors_undefinedOnBranchCutsOf, hD _ _ (hu _) _ hB, List.forall_mem_map]
    refine forall₂_congr fun t _ => forall₂_congr fun e he => ?_
    have he := List.all_eq_true.1 hex e he
    simp only [hD _ _ (hu _) _ he, ev (hu _) _ he]
  · have hFr : undefinedAtZerosOf (undefinedOnBranchCutsOf (r.withFactors L).body (r.withFactors L).offCutComplex) (r.withFactors L).excluded =
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded).withFactors L := by
      simp only [CalculusRule.withFactors, withFactors_undefinedAtZerosOf, withFactors_undefinedOnBranchCutsOf]
    rw [hFr]
    unfold CalculusRule.HoldsAt
    refine forall_congr' fun t => ?_
    simp only [show (r.withFactors L).x = r.x from rfl, show (r.withFactors L).shape = r.shape from rfl,
      show (r.withFactors L).result = r.result.withFactors L from rfl, hD _ _ (hu _) _ hR, holes, ev (hu _) _ hR]
    refine imp_congr_right fun _ => ?_
    have hint : ∀ p : String × Expr → Prop, (∀ i ∈ (r.withFactors L).integrals, p i) ↔ ∀ i ∈ r.integrals, p (i.1, i.2.withFactors L) :=
      fun p => List.forall_mem_map
    cases r.shape with
    | antideriv => simp only [hD _ _ (hu _) _ hG, ev (hu _) _ hG]
    | antiderivRec =>
      simp only [hint]
      refine and_congr (forall₂_congr fun i hi => by simp only [hD _ _ (hu _) _ (hI i hi)]) (forall_congr' fun Φ => imp_congr ?_ ?_)
      · exact forall₂_congr fun i hi => by rw [ev (hu _) _ (hI i hi)]
      · have ha := fun v => hole (fun n => Φ n v) v
        simp only [assignmentWithIntegralValues, hD _ _ (ha _) _ hG, ev (ha _) _ hG]
    | antiderivSubst =>
      simp only [hint, hval]
      refine and_congr (forall₂_congr fun i hi => and_congr ?_ (by simp only [hD _ _ (hu _) _ (hI i hi)]))
        (forall_congr' fun Φ => imp_congr ?_ ?_)
      · refine eventually_congr (.of_forall fun v => ?_)
        rw [show (r.withFactors L).substs.lookup i.1 = (r.substs.lookup i.1).map (Expr.withFactors L) from lookup_map_snd _ _ _]
        cases h : r.substs.lookup i.1 with
        | none => simp
        | some g => simp [hD _ _ (hu v) g (List.all_eq_true.1 hsub _ (pair_mem_of_lookup_eq_some h))]
      · exact forall₂_congr fun i hi => by rw [ev (hu _) _ (hI i hi)]
      · have ha := fun v => hole (fun n => Φ n (substitutedValueAtWithPowers J Q ρ' (r.withFactors L).substs r.x n v)) v
        simp only [assignmentWithSubstitutedIntegralValuesWithPowers, hval, hD _ _ (ha _) _ hG, ev (ha _) _ hG]
    | _ => exact Iff.rfl

end

theorem shape_of_canHaveFactors {L : List (String × String)} {r : CalculusRule} (hr : r.canHaveFactors L = true) :
    r.shape = .antideriv ∨ r.shape = .antiderivRec ∨ r.shape = .antiderivSubst := by
  simp only [CalculusRule.canHaveFactors, Bool.and_eq_true] at hr
  have h := hr.1.1.1.1.1.1.1.1
  split at h <;> simp_all

theorem varyingVariables_withFactors (L : List (String × String)) (r : CalculusRule) :
    (r.withFactors L).varyingVariables = r.varyingVariables := by
  simp [CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, CalculusRule.withFactors, Function.comp_def]

theorem conditions_of_canHaveFactors {L : List (String × String)} {r : CalculusRule} (hr : r.canHaveFactors L = true) :
    ∀ c ∈ r.conditions, c.isFreeOf (L.map (·.2)) = true := by
  simp only [CalculusRule.canHaveFactors, Bool.and_eq_true] at hr
  exact List.all_eq_true.1 hr.1.1.1.1.2

/-- **The old theorem with factors.**  It holds for every reading of a function variable, so also for a number times that reading. -/
theorem holdsOffAllCutsWithHeads_withFactors {hs : List HeadSemantics} {r : CalculusRule} (L : List (String × String))
    (hr : r.canHaveFactors L = true) (h : r.HoldsOffAllCutsWithHeads hs .complex) :
    (r.withFactors L).HoldsOffAllCutsWithHeads hs .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  refine holdsOffBranchCutsWithPowers_iff.2 ((holdsOnDomainOffBranchCuts_iff_forall (r := r.withFactors L) (shape_of_canHaveFactors (r := r) hr)).2
    fun env hc => ?_)
  let κ : String → ℂ := fun f => match L.lookup f with
    | some c => env c
    | none => 1
  have hκ : GivesFactors κ L env env := ⟨fun _ _ => rfl, fun f c hf => by simp only [κ, hf], fun f hf => by simp only [κ, hf]⟩
  refine (holdsOffBranchCutsAt_withFactors hr hκ (fun σ σ' hσ e he => (sameReading_and_sameBodies E κ e he _ _ hσ).1.defined)).1 ?_
  refine (holdsOnDomainOffBranchCuts_iff_forall (shape_of_canHaveFactors hr)).1
    (holdsOffBranchCutsWithPowers_iff.1 (h.2 _ (admits_scaleFunctions (κ := κ) hE))) env fun c hm => ?_
  rw [(condition_withFactors hκ (conditions_of_canHaveFactors hr c hm)).1]
  exact hc _ (List.mem_map_of_mem hm)

/-- **Principal values without the factors.** -/
theorem holdsForAllExponentsWithHeads_of_withFactors {hs : List HeadSemantics} {r : CalculusRule} (L : List (String × String))
    (hr : r.canHaveFactors L = true) (h : (r.withFactors L).HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨h.1, fun E hE => (holdsOnDomainOffBranchCuts_iff_forall (shape_of_canHaveFactors hr)).2 fun env hc => ?_⟩
  have hV : ∀ q ∈ L, q.2 ∉ r.varyingVariables := fun q hq hm => by
    simp only [CalculusRule.canHaveFactors, Bool.and_eq_true] at hr
    have := List.all_eq_true.1 hr.1.1.1.1.1.1.1.2 _ hm
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (List.mem_map.2 ⟨q, hq, rfl⟩)
  let env' : String → ℂ := fun n => if n ∈ L.map (·.2) then 1 else env n
  have hκ : GivesFactors (fun _ => 1) L env env' := ⟨fun n hn => ite_eq_right fun hm => by
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    exact hn q hq he, fun f c hf => ite_eq_left (List.mem_map.2 ⟨(f, c), pair_mem_of_lookup_eq_some hf, rfl⟩), fun _ _ => rfl⟩
  have h1 := (holdsOnDomainOffBranchCuts_iff_forall (r := r.withFactors L) (shape_of_canHaveFactors (r := r) hr)).1 (h.2 E hE) env' fun c hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    rw [← (condition_withFactors hκ (conditions_of_canHaveFactors hr d hd)).2, scaleFunctions_one]
    exact hc d hd
  have := (holdsOffBranchCutsAt_withFactors hr hκ (D' := HasValueOffCuts _ (PowerExtension.complexWithHeads _) .complex r.varyingVariables)
    (fun σ σ' hσ e he => by
      rw [(sameReading_and_sameBodies E _ e he _ _ hσ).1.hasValue _ hV, varyingVariables_withFactors])).2 h1
  rwa [scaleFunctions_one] at this

/-- **A rule with principal values from its old theorem, with weights for its function variables.** -/
theorem holdsForAllExponentsWithHeads_of_rotated_functions {hs : List HeadSemantics} {r : CalculusRule} (L : List (String × String))
    (ex : List String) (ω : List (String × Weight)) (h : r.HoldsOffAllCutsWithHeads hs .complex) (hL : r.canHaveFactors L = true)
    (hr : (r.withFactors L).canUseRotatedParameters ex ω = true) (hcut : (r.withFactors L).cutsStay ex ω = true)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x]) (hn : (r.withFactors L).hasNoConstantArguments = true := by decide) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_of_withFactors L hL
    (holdsForAllExponentsWithHeads_of_rotated ex ω (holdsOffAllCutsWithHeads_withFactors L hL h) hr (.inl hcut)
      (hex.imp (fun h => by simp [CalculusRule.withFactors, h]) fun h => by simp [CalculusRule.withFactors, h, Expr.withFactors]) hn)

end OSR.FractionalPower
