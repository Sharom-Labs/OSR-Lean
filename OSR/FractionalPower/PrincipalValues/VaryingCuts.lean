module

public import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.PrincipalValues.RotatedTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts

@[expose] public section

/-!
# Cuts that depend on roots of constants

A cut such as `b + √(b² - 4 a c) + 2 c x` moves when the parameters are rotated, so the old theorem does not say where the new one is.  It
does say that the expression has a value.  If the expression varies with `x`, its cut is thin (`cuts_are_thin_of_varying`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `f` has a nonzero derivative at every point near `t` other than `t`. -/
def VariesNear (f : ℂ → ℂ) (t : ℂ) : Prop := ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝[≠] t, HasDerivAt f (f' v) v ∧ f' v ≠ 0

/-- A polynomial of degree 1 or 2. -/
theorem variesNear_quadratic {A B C : ℂ} (h : B ≠ 0 ∨ C ≠ 0) {f : ℂ → ℂ} (hf : ∀ v, f v = A + B * v + C * v ^ 2) (t : ℂ) :
    VariesNear f t := by
  refine ⟨fun v => B + 2 * C * v, ?_⟩
  have h0 : ∀ᶠ v in 𝓝[≠] t, B + 2 * C * v ≠ 0 := by
    by_cases hC : C = 0
    · exact .of_forall fun v => by simpa [hC] using h.resolve_right (by simp [hC])
    · have h2 : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC
      by_cases ht : t = -B / (2 * C)
      · filter_upwards [self_mem_nhdsWithin] with v hv h
        exact hv (by rw [Set.mem_singleton_iff, ht, eq_div_iff h2]; linear_combination h)
      · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds ht)] with v hv h
        exact hv (by rw [eq_div_iff h2]; linear_combination h)
  filter_upwards [h0] with v hv
  refine ⟨?_, hv⟩
  rw [funext hf]
  exact (((hasDerivAt_id' v).const_mul B).const_add A |>.add (((hasDerivAt_id' v).pow 2).const_mul C)).congr_deriv (by push_cast; ring)

/-- A function that varies is off the cut near points as close as one likes. -/
theorem VariesNear.frequently_off_cut {f : ℂ → ℂ} {t : ℂ} (h : VariesNear f t) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, f v ∈ Complex.slitPlane := by
  obtain ⟨f', h⟩ := h
  have h1 : ∀ᶠ s in 𝓝[≠] t, ∀ᶠ v in 𝓝 s, HasDerivAt f (f' v) v ∧ f' v ≠ 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with s hs hst
    rwa [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
  refine frequently_frequently_nhds.1 ((h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s hs => ?_)
  obtain ⟨h2, h3⟩ := hs.self_of_nhds
  exact ((frequently_mem_slitPlane_of_hasDerivAt h2 h3).and_eventually hs).mono fun p hp =>
    hp.2.1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hp.1)

theorem frequently_all_off_cut {f : Expr → ℂ → ℂ} : ∀ {es : List Expr}, (∀ e ∈ es, ∀ t, VariesNear (f e) t) → ∀ t : ℂ,
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, ∀ e ∈ es, f e v ∈ Complex.slitPlane
  | [], _, t => Filter.Frequently.of_forall fun _ => .of_forall fun _ => by simp
  | e :: es, h, t => by
    refine frequently_frequently_nhds.1 ((frequently_all_off_cut (fun e he => h e (.tail _ he)) t).mono fun s hs => ?_)
    refine (((h e (.head _) s).frequently_off_cut).and_eventually hs.eventually_nhds).mono fun p hp => ?_
    filter_upwards [hp.1, hp.2] with v h1 h2 using List.forall_mem_cons.2 ⟨h1, h2⟩

theorem eval_int_two_pow (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u ((2 : ℤ) : ℂ) = u ^ 2 := by
  change u ^ ((2 : ℤ) : ℂ) = u ^ 2
  rw [Complex.cpow_intCast]; rfl

/-- `A + B x`. -/
theorem variesNear_linear {E : HeadInterpretation ℂ} {env : String → ℂ} {x : String} {A B : Expr} (hA : A.variesWith [x] = false)
    (hB : B.variesWith [x] = false) (h : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env B ≠ 0) (t : ℂ) :
    VariesNear (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v) (.app2 .add A (.app2 .mul B (.var x)))) t := by
  have hu : ChangesOnlyHoles env x [] fun v => Function.update env x v := fun _ _ _ => rfl
  let c (e : Expr) := evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e
  refine variesNear_quadratic (A := c A) (B := c B) (C := 0) (.inl h) (fun v => ?_) t
  simp only [evalWithPowers, eval_eq_of_not_variesWith hu hA v, eval_eq_of_not_variesWith hu hB v, Function.update_self]
  ring

/-- `A + B x + C x²`. -/
theorem variesNear_quadratic_expression {E : HeadInterpretation ℂ} {env : String → ℂ} {x : String} {A B C : Expr}
    (hA : A.variesWith [x] = false) (hB : B.variesWith [x] = false) (hC : C.variesWith [x] = false)
    (h : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env C ≠ 0) (t : ℂ) :
    VariesNear (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v)
      (.app2 .add (.app2 .add A (.app2 .mul B (.var x))) (.app2 .mul C (.pow (.var x) (.int 2))))) t := by
  have hu : ChangesOnlyHoles env x [] fun v => Function.update env x v := fun _ _ _ => rfl
  let c (e : Expr) := evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e
  refine variesNear_quadratic (A := c A) (B := c B) (C := c C) (.inr h) (fun v => ?_) t
  simp only [evalWithPowers, eval_eq_of_not_variesWith hu hA v, eval_eq_of_not_variesWith hu hB v, eval_eq_of_not_variesWith hu hC v,
    Function.update_self, eval_int_two_pow]
  rfl

/-- The square root over ℂ. -/
theorem complex_root_sq (E : HeadInterpretation ℂ) (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).root u 2 ^ 2 = u := by
  change ComplexFunctions.sqrt u ^ 2 = u
  unfold ComplexFunctions.sqrt
  simpa using Complex.cpow_nat_inv_pow u two_ne_zero

/-- `b + √(b² - 4 a c)`. -/
theorem add_root_of_discriminant_ne_zero {E : HeadInterpretation ℂ} {env : String → ℂ} {a b c : String} (ha : env a ≠ 0) (hc : env c ≠ 0) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      (.app2 .add (.var b) (.app2 .root (.app2 .add (.pow (.var b) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4))
        (.var a)) (.var c))) (.int 2))) ≠ 0 := fun h => by
  have hs := complex_root_sq E (env b ^ 2 + -1 * 4 * env a * env c)
  simp only [evalWithPowers, eval_int_two_pow] at h
  push_cast at h
  rw [eq_neg_of_add_eq_zero_right h] at hs
  exact mul_ne_zero ha hc (by linear_combination hs / 4)

/-- `√(-4 d f)`. -/
theorem root_of_neg_four_mul_ne_zero {E : HeadInterpretation ℂ} {env : String → ℂ} {d f : String} (hd : env d ≠ 0) (hf : env f ≠ 0) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var d)) (.var f)) (.int 2)) ≠ 0 := fun h => by
  have hs := complex_root_sq E (-4 * env d * env f)
  simp only [evalWithPowers] at h
  push_cast at h
  rw [h] at hs
  exact mul_ne_zero hd hf (by linear_combination hs / 4)

/-- The condition `n ≠ 0` for a parameter `n`. -/
def _root_.OSR.Condition.saysNonzero (n : String) : Condition → Bool
  | .ne (.var m) (.int 0) => m == n
  | _ => false

theorem ne_zero_of_conditionHoldsWithPrincipalValues {E : HeadInterpretation ℂ} {env : String → ℂ} {cs : List Condition}
    (hcs : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) (n : String) (h : cs.any (·.saysNonzero n) = true) : env n ≠ 0 := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
  unfold Condition.saysNonzero at h
  split at h
  · rename_i m
    obtain rfl := eq_of_beq h
    simpa [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hcs _ hc
  · cases h

/-- The integrand and the cuts have weights, so they have a value where the old theorem says it; `by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.cutsHaveWeights (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) : Bool :=
  match r.body.weight? r.varyingVariables ex ω with
  | some w => r.body.canBeRotated true r.conditions r.x r.residualIntegralHoles ex (r.weightsWithHoles ex ω) r.body.branchedParts w &&
      r.offCutComplex.all fun e => match e.weight? r.varyingVariables ex (r.weightsWithHoles ex ω) with
        | some u => e.canBeRotated false r.conditions r.x r.residualIntegralHoles ex (r.weightsWithHoles ex ω) r.body.branchedParts u
        | none => false
  | none => false

section

variable {E : HeadInterpretation ℂ} {ex : List String} {ω : List (String × Weight)}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- The cuts are thin if their expressions vary with the variable. -/
theorem cuts_are_thin_of_varying {r : CalculusRule} {w wF : Weight} {F : Expr} (hn : r.hasNoConstantArguments = true) (hr : r.canBeRotated ex ω wF F = true)
    (hF : r.body.canBeRotated true r.conditions r.x r.residualIntegralHoles ex ω r.body.branchedParts w = true)
    (hb : ∀ e ∈ r.offCutComplex, ∃ u, e.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ω r.body.branchedParts u = true)
    (h : ∀ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) →
        ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers J Q (Function.update env r.x v) r.bodyOffCuts) (env : String → ℂ)
    (hC : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c)
    (hvary : ∀ e ∈ r.offCutComplex, ∀ t, VariesNear (fun v => evalWithPowers J Q (Function.update env r.x v) e) t) (t : ℂ)
    (hd : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v) r.body) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v) r.bodyOffCuts := by
  simp only [CalculusRule.canBeRotated, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hex⟩, hc⟩, -⟩, -⟩, -⟩ := hr
  have hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ r.x ∧ s ∉ r.residualIntegralHoles := fun s hm => by
    simpa [not_or] using List.all_eq_true.1 hex s hm
  have hu : ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v := fun _ _ _ => rfl
  obtain ⟨⟨nC, nF⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
  replace hC := fun c hm => (conditionHoldsWithPrincipalValues_complexRoots_iff (nC c hm)).2 (hC c hm)
  have hd' := hd
  replace hd := hd.mono fun _ => (hasValueOffCuts_complexRoots_iff nF).2
  have hG : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ r.offCutComplex, ∀ᶠ v in 𝓝 t,
      DefinedWithPowers J Q (rotateParameters δ ω env (Function.update env r.x v)) e →
        HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v) e := by
    refine (Set.Finite.eventually_all (List.finite_toSet r.offCutComplex)).2 fun e he => ?_
    obtain ⟨u, hu'⟩ := hb e he
    exact (eventually_rotated_eq hC hu (fun h => absurd h (by simp)) hex hd hu').mono fun δ h => h.mono fun v h hv => hasValueOffCuts_of_complexRoots (h.2.2 hv)
  obtain ⟨δ, hC', hF', hG'⟩ := ((eventually_conditions_rotated hc hC).and
    ((eventually_rotated_eq hC hu (fun _ => rfl) hex hd hF).and hG)).exists
  simp only [rotateParameters_update (exponentialBase?_eq_none_of_canBeRotated hF _ (.head _))] at hF' hG'
  have hr := rotation_ne_zero δ ((weightOf ω r.x).val env)
  have h1 := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff hr).2
    (by filter_upwards [hd, hF'] with v h h' using h'.2.1 trivial h))
  have h2 : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers J Q
      (Function.update (rotateParameters δ ω env env) r.x (v * rotation δ ((weightOf ω r.x).val env))) r.bodyOffCuts := by
    intro hn
    exact h1 ((eventually_nhds_mul_iff hr).2 (hn.mono fun s hs h => hs ((eventually_nhds_mul_iff hr).1 h)))
  have hG' := (Set.Finite.eventually_all (List.finite_toSet r.offCutComplex)).2 hG'
  refine frequently_frequently_nhds.1 ((h2.and_eventually (hG'.and hd').eventually_nhds).mono fun s hs => ?_)
  refine ((frequently_all_off_cut hvary s).and_eventually (hs.1.and hs.2).eventually_nhds).mono fun p hp => ?_
  filter_upwards [hp.1, hp.2] with v h3 h4
  exact hasValueOffCuts_undefinedOnBranchCutsOf h4.2.2 fun e he =>
    ⟨h4.2.1 e he (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h4.1).2 e he).1, h3 e he⟩

end

/-- **A rule with principal values from its old theorem, if the expressions on whose cuts it says nothing vary with the variable.** -/
theorem holdsForAllExponentsWithHeads_of_rotated_of_varying {hs : List HeadSemantics} {r : CalculusRule} (ex : List String)
    (ω : List (String × Weight)) (h : r.HoldsOffAllCutsWithHeads hs .complex) (hr : r.canUseRotatedParameters ex ω = true)
    (hw : r.cutsHaveWeights ex ω = true)
    (hvary : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ e ∈ r.offCutComplex, ∀ t, VariesNear (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env r.x v) e) t)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x]) (hn : r.hasNoConstantArguments = true := by decide) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine holdsForAllExponentsWithHeads_of_rotated_of_thin ex ω h hr (fun E hE hne env hc t => ?_) hex hn
  unfold CalculusRule.canUseRotatedParameters at hr
  unfold CalculusRule.cutsHaveWeights at hw
  split at hr
  · rename_i w hb
    rw [hb] at hw
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hw
    refine cuts_are_thin_of_varying hn hr h1 (fun e he => ?_) ((holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)).1 hne) env hc (hvary E env hc) t
    have := List.all_eq_true.1 h2 e he
    split at this
    · exact ⟨_, this⟩
    · cases this
  · cases hr

end OSR.FractionalPower
