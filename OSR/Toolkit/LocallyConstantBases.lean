module

public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LocallyConstantSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.VariableExcludedPoints
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# Locally constant factors with several new bases

`Bases` says that the bases of the new integral have their powers where the integrand has a value.
Over ℂ that holds off their branch cuts (`restrictedIntegrandHasValueAndPowers_complex`); over ℝ it is shown for each rule.
`holdsForAllExponentsWithHeads_reduction_off_branch_cuts` proves a rule over ℂ with the branch cuts of these bases left out.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `F'` has a value near `x`, `F` has it, and each `(v, q)` in `zs` has the power `v ^ q`
(`v ≠ 0` for `q = 0`). -/
def RestrictedIntegrandHasValueAndPowers {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (cs : List Condition)
    (F F' : Expr) (zs : List (Expr × Expr)) : Prop :=
  ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
    (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F') →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) ∧
      exprValue I P (Function.update env "x" x) F' = exprValue I P (Function.update env "x" x) F ∧
      ∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
        (exprValue I P (Function.update env "x" x) z.2)

/-- `InterpretationLaws.rewriting_holds_of_logarithmic_derivative` for an integrand `F'` with the value of `F`. -/
theorem InterpretationLaws.rewriting_holds_of_equal_logarithmic_derivatives {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F F' C H : Expr} {n : String} {zs : List (Expr × Expr)}
    (hB : RestrictedIntegrandHasValueAndPowers I P cs F F' zs) (l : Expr) (hl : symbolicLogarithmicDerivative C = some l)
    (hn : (decide (n ≠ "x") && containsNoIntegral [n] C) = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
        (exprValue I P (Function.update env "x" x) z.2)) →
        TermIsDefined I P (Function.update env "x" x) H ∧ ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C ∧
          exprValue I P (Function.update env "x" x) l = 0 ∧
          exprValue I P (Function.update env "x" x) C * exprValue I P (Function.update env "x" x) H =
            exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F' (.app2 .mul C (.var n)) [(n, H)] :=
  L.rewriting_holds_of_logarithmic_derivative l hl hn fun env hc x hF => by
    obtain ⟨h1, h2, h3⟩ := hB env hc x hF
    rw [h2]
    exact h env hc x h1 h3

/-- Over ℂ, off the branch cuts `es` and away from the zeros of `ps`. -/
theorem restrictedIntegrandHasValueAndPowers_complex (E : HeadInterpretation ℂ) (cs : List Condition) (F : Expr) (es ps : List Expr)
    (zs : List (Expr × Expr)) (h : ∀ z ∈ zs, z.1 ∈ es ∨ z.1 ∈ ps ∧ z.2 = .int 0) :
    RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) cs F (undefinedAtZerosOf (undefinedOnBranchCutsOf F es) ps) zs := by
  intro env _ x hF
  have L := InterpretationLaws.complexWithHeads E
  have h1 := fun v => (definedWithPowers_excludedExpressionsNonzero (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    (Function.update env "x" v) (undefinedOnBranchCutsOf F es) ps)
  refine ⟨hF.mono fun v hv => ?_, ?_, fun z hz => ?_⟩
  · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1
      ((h1 v).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1).1
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_excludedExpressionsNonzero, evalWithPowers_undefinedOnBranchCutsOf]
  · obtain ⟨h2, h3⟩ := (h1 x).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)
    rcases h z hz with h4 | ⟨h4, h5⟩
    · have := (((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 h2).2 _ h4).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at this
      exact .inl this
    · have := (h3 _ h4).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at this
      exact .inr ⟨this, 0, by simp [h5, exprValue]⟩

/-- Over ℝ, away from the zeros of `ps`. -/
theorem restrictedIntegrandHasValueAndPowers_real (E : HeadInterpretation ℝ) (cs : List Condition) (F : Expr) (ps : List Expr)
    (zs : List (Expr × Expr))
    (h : ∀ env : String → ℝ, AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env cs → ∀ x : ℝ,
      (∀ᶠ v in 𝓝 x, TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) F) →
      (∀ p ∈ ps, exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) p ≠
        0) →
      ∀ z ∈ zs, (PowerExtension.realWithHeads E).powDefined
        (exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) z.1)
        (exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) z.2)) :
    RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) cs F (undefinedAtZerosOf F ps) zs := by
  intro env hc x hF
  have L := InterpretationLaws.realWithHeads E
  have h1 := fun v => (definedWithPowers_excludedExpressionsNonzero (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    (Function.update env "x" v) F ps)
  have h2 := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((h1 v).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  refine ⟨h2, ?_, h env hc x h2 fun p hp => ?_⟩
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_excludedExpressionsNonzero]
  · have := (((h1 x).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2 p hp).2
    rwa [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at this

/-- **A rule with the branch cuts `es` of its new bases left out.** -/
theorem holdsForAllExponentsWithHeads_reduction_off_branch_cuts {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es ps : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = ps)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions r.body (e :: es))
    (hex : ps = [] ∨ ps = [.var "x"])
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (e :: es)) ps) r.result r.integrals) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  have := h E
  rcases hex with rfl | rfl
  · simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
    exact this
  · simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
    exact ⟨excludedPointsAreIsolated_var, this⟩

/-- Branch cuts of bases that vary, for a rule whose body has a value only where they have. -/
theorem branchCutsAreThin_of_varying_bases {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      ∀ t : ℂ, t ≠ 0 → (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) F) → ∀ e ∈ es,
        (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) e) ∧
        HasNonzeroDerivativeNear t fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) e) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun env hc t ht e he => ?_
  have key : ∀ᶠ t in 𝓝[≠] t, ∃ᶠ s in 𝓝 t, (∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧
      (∀ᶠ v in 𝓝 s, ContinuousAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) v) ∧
      ∃ f' ≠ 0, HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' s := by
    have h0 : ∀ᶠ s in 𝓝[≠] t, s ≠ 0 := by
      rcases eq_or_ne t 0 with rfl | h
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [h0, nhdsWithin_le_nhds (eventually_eventually_nhds.2 ht)] with t h0 ht
    obtain ⟨hd, f', hf⟩ := h env (L.allConditionsHold_of_conditions_with_heads hc) t h0
      (ht.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) e he
    simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hf
    have h1 : ∀ᶠ s in 𝓝[≠] t, (∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧ ∀ᶠ v in 𝓝 s,
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd),
        eventually_eventually_nhdsWithin.2 hf, self_mem_nhdsWithin] with s hds hs hst
      rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
      exact ⟨hds.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv, hs⟩
    exact (h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s hs =>
      ⟨hs.1, hs.2.mono fun _ h => h.1.continuousAt, f' s, hs.2.self_of_nhds.2,
        hs.2.self_of_nhds.1⟩
  exact frequently_frequently_nhds.1 (key.frequently.filter_mono nhdsWithin_le_nhds)

theorem InterpretationLaws.conditionHoldsWithPowers_of_mem_of_allConditionsHold {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {env : String → 𝕜} : ∀ {cs : List Condition}, AllConditionsHold I P env cs → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c
  | [], _, _, h => by simp at h
  | d :: _, hc, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (L.conditionHoldsWithPowers_iff_conditionHolds env c).2 hc.1
    · exact L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2 c h

/-- A base that moves by its shape (`variesWithVariableUnderConditions`). -/
theorem hasNonzeroDerivativeNear_of_varying_base {E : HeadInterpretation ℂ} {cs : List Condition} {env : String → ℂ} {t : ℂ} (z : Expr)
    (hc : AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs)
    (hm : variesWithVariableUnderConditions cs "x" z = true)
    (hd : ∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) z) :
    (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) z) ∧
    HasNonzeroDerivativeNear t fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) z := by
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨hd, ?_⟩
  have := (hasNonzeroDerivativeNear_of_variesWithVariableUnderConditions (L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc) z hm (hd.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).2
  simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using this

/-- `c + b / x ^ 2 + a / x ^ 4` varies. -/
theorem hasNonzeroDerivativeNear_quadratic_in_inv_sq {t a b : ℂ} (c : ℂ) (h0 : t ≠ 0) (ha : a ≠ 0) :
    HasNonzeroDerivativeNear t fun v => c + b * (v ^ 2)⁻¹ + a * (v ^ 4)⁻¹ := by
  have hy : ∀ v : ℂ, v ≠ 0 → HasDerivAt (fun v => (v ^ 2)⁻¹) (-(2 * v) / (v ^ 2) ^ 2) v :=
    fun v hv => by simpa using (hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv)
  have hn := eventually_ne_nhds h0
  have h1 : HasNonzeroDerivativeNear t fun v => (v ^ 2)⁻¹ := ⟨_, nhdsWithin_le_nhds (hn.mono fun v hv =>
    ⟨hy v hv, div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hv))
      (pow_ne_zero _ (pow_ne_zero _ hv))⟩)⟩
  have h2 := hasNonzeroDerivativeNear_quadratic (b := b) h1 (hn.mono fun v hv => (hy v hv).differentiableAt)
    (.inr ha)
  refine (h2.const_add c).congr fun v => ?_
  rw [inv_pow, ← pow_mul, add_assoc]

/-- `c + k exp (a + b x)` varies. -/
theorem hasNonzeroDerivativeNear_exp (t c a : ℂ) {k b : ℂ} (hk : k ≠ 0) (hb : b ≠ 0) :
    HasNonzeroDerivativeNear t fun v => c + k * Complex.exp (a + b * v) :=
  ⟨fun v => k * (Complex.exp (a + b * v) * b), .of_forall fun v =>
    ⟨((((hasDerivAt_id' v).const_mul b).const_add a).cexp.const_mul k).const_add c |>.congr_deriv
      (by simp), mul_ne_zero hk (mul_ne_zero (Complex.exp_ne_zero _) hb)⟩⟩

/-- `cosh (a + b x)` varies. -/
theorem hasNonzeroDerivativeNear_cosh (t a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    HasNonzeroDerivativeNear t fun v => Complex.cosh (a + b * v) := by
  have h1 : ∀ v : ℂ, HasDerivAt (fun v => a + b * v) b v := fun v =>
    (((hasDerivAt_id' v).const_mul b).const_add a).congr_deriv (by simp)
  have ha : AnalyticAt ℂ (fun v => Complex.sinh (a + b * v)) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (.of_forall fun v => (h1 v).csinh.differentiableAt)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h2 := (h1 t).csinh.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h)
    have h3 := Complex.cosh_sq_sub_sinh_sq (a + b * t)
    rw [h.self_of_nhds, (mul_eq_zero.1 h2).resolve_right hb] at h3
    norm_num at h3
  · exact ⟨_, h.mono fun v hv => ⟨(h1 v).ccosh, mul_ne_zero hv hb⟩⟩

/-- The cuts are thin if they are where `c` holds, and if nothing lies on them where it doesn't. -/
theorem branchCutsAreThin_of_condition {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr} (c : Condition)
    (h : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" (c :: cs) F es)
    (h0 : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      ¬ConditionHolds (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) F) → ∀ v : ℂ, ∀ e ∈ es,
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∧
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∈
          Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es := by
  have L := InterpretationLaws.complexWithHeads E
  intro env hcs t hF
  by_cases hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c
  · exact h env (List.forall_mem_cons.2 ⟨hc, hcs⟩) t hF
  · have h1 := h0 env (L.allConditionsHold_of_conditions_with_heads hcs) (fun h => hc ((L.conditionHoldsWithPowers_iff_conditionHolds env c).2 h)) t
      (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
    exact (hF.eventually_nhds.mono fun s hs => hs.mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_complex F es).2 ⟨hv, fun e he => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h1 v e he).1, by
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; exact (h1 v e he).2⟩⟩).frequently

/-- Over ℝ a power of `z` has a value where the same power of a positive multiple has one. -/
theorem powDefined_of_eq_pos_mul_real {E : HeadInterpretation ℝ} {u z k p : ℝ} (h : (PowerExtension.realWithHeads E).powDefined u p)
    (hk : 0 < k) (e : u = k * z) : (PowerExtension.realWithHeads E).powDefined z p := by
  rcases h with h | ⟨h0, h⟩
  · exact .inl (pos_of_mul_pos_right (e ▸ h) hk.le)
  · exact .inr ⟨fun hz => h0 (by rw [e, hz, mul_zero]), h⟩

/-- The same for `u = k / z`. -/
theorem powDefined_of_mul_eq_pos_real {E : HeadInterpretation ℝ} {u z k p : ℝ} (h : (PowerExtension.realWithHeads E).powDefined u p)
    (hk : 0 < k) (e : u * z = k) : (PowerExtension.realWithHeads E).powDefined z p := by
  rcases h with h | ⟨h0, h⟩
  · exact .inl (pos_of_mul_pos_right (e ▸ hk) h.le)
  · exact .inr ⟨fun hz => hk.ne (by rw [← e, hz, mul_zero]), h⟩

/-- Over ℝ a power of `u v` has a value where the powers of `u` and `v` have one. -/
theorem powDefined_of_eq_product_real {E : HeadInterpretation ℝ} {u v z p : ℝ}
    (h1 : (PowerExtension.realWithHeads E).powDefined u p) (h2 : (PowerExtension.realWithHeads E).powDefined v p)
    (e : z = u * v) : (PowerExtension.realWithHeads E).powDefined z p := by
  subst e
  rcases h1 with h1 | ⟨h1, h⟩ <;> rcases h2 with h2 | ⟨h2, h'⟩
  · exact .inl (mul_pos h1 h2)
  · exact .inr ⟨mul_ne_zero h1.ne' h2, h'⟩
  · exact .inr ⟨mul_ne_zero h1 h2.ne', h⟩
  · exact .inr ⟨mul_ne_zero h1 h2, h⟩

end OSR.Toolkit
