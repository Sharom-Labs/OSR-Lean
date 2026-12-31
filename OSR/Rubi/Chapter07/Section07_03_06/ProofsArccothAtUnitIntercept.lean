module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def unitInterceptHeads : HeadInterpretation ℂ := { HeadInterpretation.none with
  fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def unitInterceptEnv (s : String) : ℂ :=
  if s = "c" then 0 else if s = "e" then 1 / 2 else 1

/-- Keep the printed selectors, before testing the written constant divisor. -/
def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting with
    id := "integration.rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted"
    conditions := .nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) ::
      rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting.conditions.take 3
    offCutComplex := [] }

def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads : List HeadSemantics := []

local macro "intercept_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, unitInterceptHeads, unitInterceptEnv,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, Expr.args, Expr.closed, Expr.variesWith, Expr.varList, Function.update,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, assignmentWithIntegralValues,
    intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.cpow_ofNat])

private theorem unit_intercept_source :
    (CoverageReading.complex unitInterceptHeads).SourceAt rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted unitInterceptEnv 1 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      intercept_simp [CoverageReading.complex, Complex.div_re, Complex.div_im, ← one_div, one_half_ne_int]
  · have hnear (f : ℂ → ℂ) (hf : ContinuousAt f 1) (h1 : f 1 ∈ Complex.slitPlane) :
        ∀ᶠ v in 𝓝 (1 : ℂ), f v ∈ Complex.slitPlane :=
      hf.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
    have hp := hnear (fun v => v + (1 / 2 : ℂ) * v ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.add_re])
    have ha := hnear (fun v => 1 + v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    have hi : ContinuousAt (fun v : ℂ => (1 + v)⁻¹) 1 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have hm := hnear (fun v => 1 - (1 + v)⁻¹) (continuousAt_const.sub hi)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.inv_re, Complex.normSq])
    have hn := hnear (fun v => 1 + (1 + v)⁻¹) (continuousAt_const.add hi)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.inv_re, Complex.normSq])
    filter_upwards [hp, ha, hm, hn] with v hv ha hm hn
    intercept_simp [CoverageReading.complex, hv, ha, hm, hn, Complex.slitPlane_ne_zero ha]

/-- At `a=b=d=p=n=x=1`, `c=0`, `e=1/2`, and `u=1`, the source is regular but
its written result contains division by `1-a²=0`. -/
theorem rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hr := (h.2 unitInterceptHeads (by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads, HeadInterpretation.Admits])).2.2
  change rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted) rfl ?_ unitInterceptEnv 1 unit_intercept_source.1 unit_intercept_source.2 ?_ hr
  · intro j hj
    simp only [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro Φ
    intercept_simp [CoverageReading.complex, Complex.zero_re]

abbrev arccothAffineReciprocal : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))

abbrev arccothQuadraticWeight : Expr :=
  .app2 .mul (.fn "u" (.args [.var "x"]))
    (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))

abbrev arctanhExponential (z : Expr) : Expr :=
  .app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh z))

abbrev arctanhPrincipalFactors (z : Expr) : Expr :=
  let q := Expr.app2 .div (.var "n") (.int 2)
  .app2 .mul (.pow (.app2 .add (.int 1) z) q) (.pow (.app2 .sub (.int 1) z) (.app1 .neg q))

/-- Split only the arccoth exponential. Do not normalize the quadratic power by the intercept. -/
def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors : CalculusRule :=
  { rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted with
    id := rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting.id ++ "OnPrincipalFactors"
    conditions := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul arccothQuadraticWeight (arctanhPrincipalFactors arccothAffineReciprocal))] }

def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.heads : List HeadSemantics := []

local notation "D(" E ")" => HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
  (PowerExtension.complexWithHeads E) PrincipalDomain.complex ["x", "I1"]
local notation "V(" E ")" => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
  (PowerExtension.complexWithHeads E)

private theorem arctanh_principal_factors_on_source {E : HeadInterpretation ℂ} {z : Expr} {ρ : String → ℂ}
    (hz : z.variesWith ["x", "I1"] = true) (hF : D(E) ρ (arctanhExponential z)) :
    D(E) ρ (arctanhPrincipalFactors z) ∧ V(E) ρ (arctanhPrincipalFactors z) = V(E) ρ (arctanhExponential z) := by
  let w := V(E) ρ z
  have hF' : D(E) ρ z ∧ 1 + w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane := by
    change True ∧ D(E) ρ z ∧ (match z.variesWith ["x", "I1"] with
      | true => 1 + w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane
      | false => 1 + w ≠ 0 ∧ 1 - w ≠ 0) at hF
    simpa [hz] using hF
  have hvp : (Expr.app2 .add (.int 1) z).variesWith ["x", "I1"] = true := by
    simpa [Expr.variesWith, Expr.varList] using hz
  have hvm : (Expr.app2 .sub (.int 1) z).variesWith ["x", "I1"] = true := hvp
  constructor
  · simp only [arctanhPrincipalFactors, HasValueOffCuts, evalWithPowers, Int.cast_ofNat, Int.cast_one,
      true_and, hvm, hvp]
    exact ⟨⟨hF'.1, by norm_num, Or.inr (Or.inl hF'.2.1)⟩, hF'.1, by norm_num, Or.inr (Or.inl hF'.2.2)⟩
  · simp only [arctanhPrincipalFactors, arctanhExponential, evalWithPowers, Int.cast_ofNat, Int.cast_one,
      PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    change (1 + w) ^ (ρ "n" / 2) * (1 - w) ^ (-(ρ "n" / 2)) = Complex.exp (ρ "n" * ComplexFunctions.arctanh w)
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hF'.2.1),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hF'.2.2), ← Complex.exp_add]
    congr 1
    unfold ComplexFunctions.arctanh
    ring

theorem rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors_holds_complex :
    rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.HoldsForAllExponentsWithHeads rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.heads], fun E _ => ⟨by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted], by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting], ?_⟩⟩
  intro env _ t hF
  change ∀ᶠ v in 𝓝 t, D(E) (Function.update env "x" v)
    (.app2 .mul arccothQuadraticWeight (arctanhExponential arccothAffineReciprocal)) at hF
  let H := Expr.app2 .mul arccothQuadraticWeight (arctanhPrincipalFactors arccothAffineReciprocal)
  have hv : ∀ᶠ v in 𝓝 t, D(E) (Function.update env "x" v) H ∧
      V(E) (Function.update env "x" v) H = V(E) (Function.update env "x" v) rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.body := by
    filter_upwards [hF] with v hv
    obtain ⟨hd, he⟩ := arctanh_principal_factors_on_source
      (z := arccothAffineReciprocal) (by decide) hv.2
    refine ⟨⟨hv.1, hd⟩, ?_⟩
    change V(E) (Function.update env "x" v) arccothQuadraticWeight *
      V(E) (Function.update env "x" v) (arctanhPrincipalFactors arccothAffineReciprocal) =
      V(E) (Function.update env "x" v) arccothQuadraticWeight *
      V(E) (Function.update env "x" v) (arctanhExponential arccothAffineReciprocal)
    rw [he]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hv.mono fun _ h => h.1
  · have h := hΦ ("I1", H) List.mem_cons_self
    change HasDerivAt (Φ "I1") (V(E) (Function.update env "x" t) H) t at h
    rw [hv.self_of_nhds.2] at h
    change HasDerivAt (Φ "I1") (V(E) (Function.update env "x" t)
      rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors.body) t
    exact h

/-- The principal factors cover every written complex source point. -/
theorem rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted_covered_by_variants_complex :
    rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.CoveredByVariants [] [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors] .complex := by
  refine ⟨by simp, by decide, ⟨unitInterceptHeads, unitInterceptEnv, 1, by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads, HeadInterpretation.Admits], unit_intercept_source⟩, ?_⟩
  intro E _ env t h
  exact ⟨rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors, List.mem_singleton_self _, by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingOnPrincipalFactors], h.2⟩

end OSR.Rubi
