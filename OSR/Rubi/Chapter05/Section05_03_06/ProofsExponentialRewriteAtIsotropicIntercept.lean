module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Exponential inverse tangent rewrites at an isotropic affine intercept -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def isotropicInterceptHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.imaginaryUnit.sym, .point (fun xs => match xs with | [] => Complex.I | _ => 0) (fun xs => xs = []))] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def isotropicInterceptSample (d : ℂ) (s : String) : ℂ :=
  if s = "a" then Complex.I else if s = "c" then 0 else if s = "d" then d
  else if s = "b" ∨ s = "e" then 1 - Complex.I else 1

private def affineChart (x : ℂ) : ℂ := Complex.I + (1 - Complex.I) * x

private theorem affine_chart_at_one : affineChart 1 = 1 := by simp [affineChart]

private theorem positive_chart (f : ℂ → ℂ) (hc : Continuous f) (ht : f 1 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 (1 : ℂ), f x ∈ Complex.slitPlane :=
  hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ht)

private theorem half_i_not_integer (k : ℤ) : Complex.I * (1 / 2 : ℂ) ≠ ↑k := by
  intro h
  have h' := congrArg Complex.im h
  norm_num [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.normSq] at h'

local macro "iso_intercept" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, isotropicInterceptHeads, isotropicInterceptSample, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.args, Expr.closed, Function.update,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.I_sq,
    PrincipalDomain.complex, HeadInterpretation.ofList, lookupMeaning, assignmentWithIntegralValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- The printed tests allow `1+a²=0` on the integral-order alternative. -/
def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting with
    id := "integration.rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted"
    legacyId := none
    conditions := (rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.conditions.take 3)
    offCutComplex := [] }

def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads : List HeadSemantics := rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads

/-- The written scale is undefined although the moving affine argument is regular. -/
theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hE : isotropicInterceptHeads.Admits HeadSemantics.complex rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads := by
    simp [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads, isotropicInterceptHeads, Heads.imaginaryUnit,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning]
    intro xs
    cases xs <;> rfl

  have hr := (h.2 isotropicInterceptHeads hE).2.2
  change rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted) rfl ?_ (isotropicInterceptSample (2 * Complex.I)) 1 ?_ ?_ ?_ hr
  · intro j hj
    simp only [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      iso_intercept [Heads.imaginaryUnit, half_i_not_integer, show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by norm_num⟩] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · have ha : Continuous affineChart := by unfold affineChart; fun_prop
    have hbase := positive_chart (fun x => (2 * Complex.I) * x + (1 - Complex.I) * x ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im])
    have harg := positive_chart (fun x => 1 + affineChart x ^ 2) (by fun_prop)
      (by simp [affine_chart_at_one, Complex.mem_slitPlane_iff])
    filter_upwards [hbase, harg] with x hx hz
    exact (by
      iso_intercept [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, affineChart, hx, hz]
      exact hz)
  · intro Φ
    iso_intercept [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, Heads.imaginaryUnit]

/-- The printed tests allow `1+a²=0` on the integral-order alternative. -/
def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting with
    id := "integration.rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted"
    legacyId := none
    conditions := .nint (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))) ::
      .eq (.app2 .mul (.var "b") (.var "d"))
        (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "e")) ::
      (rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.conditions.drop 1 |>.take 2)
    offCutComplex := [] }

def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads : List HeadSemantics := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads

/-- The written scale is undefined although the moving affine argument is regular. -/
theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hE : isotropicInterceptHeads.Admits HeadSemantics.complex rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads := by
    simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads, isotropicInterceptHeads, Heads.imaginaryUnit,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning]
    intro xs
    cases xs <;> rfl

  have hr := (h.2 isotropicInterceptHeads hE).2.2
  change rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted) rfl ?_ (isotropicInterceptSample (-2 * Complex.I)) 1 ?_ ?_ ?_ hr
  · intro j hj
    simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      iso_intercept [Heads.imaginaryUnit, half_i_not_integer, show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by norm_num⟩] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · have ha : Continuous affineChart := by unfold affineChart; fun_prop
    have hbase := positive_chart (fun x => (-2 * Complex.I) * x + (1 - Complex.I) * x ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im])
    have haz := eventually_ne_nhds (show affineChart 1 ≠ 0 by simp [affine_chart_at_one])
    have harg : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + (affineChart x)⁻¹ ^ 2 ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun x => 1 + (affineChart x)⁻¹ ^ 2) 1 := by
        exact continuousAt_const.add ((ha.continuousAt.inv₀ (by simp [affine_chart_at_one])).pow 2)
      exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [affine_chart_at_one, Complex.mem_slitPlane_iff]))
    have hne : ∀ᶠ x in 𝓝 (1 : ℂ), affineChart x ≠ 0 := ha.continuousAt.eventually haz
    filter_upwards [hbase, hne, harg] with x hx h0 hz
    exact (by
      iso_intercept [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, affineChart, hx, h0, hz]
      exact ⟨Or.inl (by simpa only [neg_mul] using hx), Or.inl h0, by simpa only [affineChart, inv_pow] using hz⟩)
  · intro Φ
    iso_intercept [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, Heads.imaginaryUnit]

end OSR.Rubi
