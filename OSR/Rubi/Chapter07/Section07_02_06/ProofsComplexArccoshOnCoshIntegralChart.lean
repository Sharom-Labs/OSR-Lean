module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules008To015
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_02_06.ArccoshClosedFormCharts
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Complex arccosh rules on the written CoshIntegral chart

The shift is unrestricted. The only additional local requirement is that the written
CoshIntegral argument stay off its cut. That cut removes no open subset of the source
chart, because the argument has nonzero derivative there.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem quadratic_arccosh_nonzero {c d v : ℂ} (hc : c - 1 ∉ Complex.slitPlane)
    (h : c + d * v ^ 2 - 1 ∈ Complex.slitPlane) : d ≠ 0 ∧ v ≠ 0 :=
  ⟨fun hd => hc (by simpa [hd] using h), fun hv => hc (by simpa [hv] using h)⟩

def shiftedArccoshSample : String → ℂ := fun s => if s = "a" then 2 + Complex.I else 1

private theorem shiftedArccoshSample_domain {y : ℝ} (hy : 1 < y) :
    (y : ℂ) - 1 ∈ Complex.slitPlane ∧
    (2 + Complex.I + ComplexFunctions.arccosh (y : ℂ)) ≠ 0 ∧
    (2 + Complex.I + ComplexFunctions.arccosh (y : ℂ)) * 2⁻¹ ∈ Complex.slitPlane := by
  have ha := Real.arcosh_pos hy
  rw [ComplexArccosh.arccosh_ofReal hy.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    linarith
  · intro h
    have h' := congrArg Complex.im h
    norm_num [Complex.add_im] at h'
  · rw [Complex.mem_slitPlane_iff]
    right
    rw [show (2 : ℂ)⁻¹ = Complex.ofReal ((2 : ℝ)⁻¹) by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]]
    norm_num [Complex.im_mul_ofReal, Complex.add_im]

private theorem shifted_arccosh_hasDerivAt {a b c d v : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0)
    (h : c + d * v ^ 2 - 1 ∈ Complex.slitPlane) :
    ∃ w ≠ 0, HasDerivAt (fun u => (a + b * ComplexFunctions.arccosh (c + d * u ^ 2)) * (b⁻¹ * 2⁻¹)) w v := by
  have h' := (ComplexArccosh.hasStrictDerivAt_arccosh h).hasDerivAt.comp v
    (hasDerivAt_const_add_const_mul_sq c d v)
  refine ⟨_, ?_, ((h'.const_mul b).const_add a).mul_const (b⁻¹ * 2⁻¹)⟩
  have h1 := OSR.SymbolicDerivative.FnC.sqrt_ne_zero h
  have h2 := OSR.SymbolicDerivative.FnC.sqrt_ne_zero (ComplexArccosh.add_one_mem_slitPlane_of_sub_one_mem h)
  simp [hb, hd, hv, h1, h2]

private theorem shifted_arccosh_eventually_nonzero_deriv {E : HeadInterpretation ℂ} {a b c d t : ℂ}
    (hb : b ≠ 0) (hc : c - 1 ∉ Complex.slitPlane)
    (hh : ∀ᶠ v in 𝓝 t, c + d * v ^ 2 - 1 ∈ Complex.slitPlane) :
    ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
      ((FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arccosh (c + d * v ^ 2) ∧ 2 * b ≠ 0) ∧
      HasDerivAt (fun u => (a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .arccosh
        (c + d * u ^ 2)) * (2 * b)⁻¹) (f' v) v ∧ f' v ≠ 0 := by
  classical
  have hd := (quadratic_arccosh_nonzero hc hh.self_of_nhds).1
  refine ⟨fun v => if h : c + d * v ^ 2 - 1 ∈ Complex.slitPlane then
    (shifted_arccosh_hasDerivAt (a := a) hb hd (quadratic_arccosh_nonzero hc h).2 h).choose else 0, ?_⟩
  filter_upwards [hh] with v hv
  simp only [dite_eq_left hv]
  have h := (shifted_arccosh_hasDerivAt (a := a) hb hd (quadratic_arccosh_nonzero hc hv).2 hv).choose_spec
  exact ⟨⟨hv, mul_ne_zero (by norm_num) hb⟩, by rw [mul_inv_rev]; exact h.2, h.1⟩

/-- The written rule with no restriction on the shift, off the CoshIntegral cut. -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart : CalculusRule := { rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
  excluded := []
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads : List HeadSemantics := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads

private theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.x rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex := by
  refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
  simp only [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.not_mem_nil] at hc hF ⊢
  read_rule at hc hF ⊢
  have hb := hc
  exact shifted_arccosh_eventually_nonzero_deriv hb
    (by norm_num [Complex.mem_slitPlane_iff] : (1 : ℂ) - 1 ∉ Complex.slitPlane)
    (hF.mono fun _ h => h.1)

/-- Correct on the exact local cut domain of the displayed result. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_holds_complex :
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
    rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ?_⟩
  refine ⟨rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin E, ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions
    (undefinedOnBranchCutsOf rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex) rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.result
  intro env hc t hF
  have h := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  simp only [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hc
  read_rule at hc
  have hb := hc
  have hBody := h.mono fun _ hv => hv.1
  let K := PowerDerivativeLaws.complexWithHeads E
  have hc0 : (1 : ℂ) - 1 ∉ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ v in 𝓝 t, 1 + (env "d" * v ^ 2) - 1 ∈ Complex.slitPlane := by
    have hsrc := hBody
    simp only [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate] at hsrc
    read_rule at hsrc
    simp only [K.pow_two] at hsrc
    exact hsrc.mono fun _ hv => hv.1.2
  have hd := (quadratic_arccosh_nonzero hc0 hh.self_of_nhds).1
  have hD : ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) ∈ Complex.slitPlane :=
    h.mono fun _ hv => (hv.2 _ (by simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart])).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  have hShi := Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  have hChi := Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  refine rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K (HalfPowerDerivativeLaws.complex E)
    hShi hChi (fun _ => trivial) env t hb hd ?_ ?_
  · filter_upwards [hBody, hh] with v hv hy
    refine ⟨hv, ?_⟩
    simp only [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    read_rule
    exact (quadratic_arccosh_nonzero hc0 hy).2
  · read_rule at hD
    simpa only [K.pow_neg_one, K.pow_two, mul_inv_rev, mul_comm (2 : ℂ)⁻¹] using hD

/-- The new chart contains `a=2+i`, `b=d=1`, `x=2`, without a real shift. -/
theorem rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_instance :
    let r := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList []
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P shiftedArccoshSample c) ∧
      DefinedWithPowers I P (Function.update shiftedArccoshSample "x" 2) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  read_rule
  let K := PowerDerivativeLaws.complexWithHeads (HeadInterpretation.ofList [])
  have h := shiftedArccoshSample_domain (y := 5) (by norm_num)
  simp only [K.pow_neg_one, K.pow_two]
  push_cast at h
  norm_num [shiftedArccoshSample]
  exact ⟨⟨h.1, Or.inl h.2.1⟩, h.1, by rw [one_div]; exact h.2.2⟩

/-- The written rule with no restriction on the shift, off the CoshIntegral cut. -/
def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart : CalculusRule := { rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9"
  excluded := []
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads : List HeadSemantics := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads

private theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.x rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex := by
  refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
  simp only [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.not_mem_nil] at hc hF ⊢
  read_rule at hc hF ⊢
  have hb := hc
  exact shifted_arccosh_eventually_nonzero_deriv hb
    (by norm_num [Complex.mem_slitPlane_iff] : (-1 : ℂ) - 1 ∉ Complex.slitPlane)
    (hF.mono fun _ h => h.1)

/-- Correct on the exact local cut domain of the displayed result. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_holds_complex :
    rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
    rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ?_⟩
  refine ⟨rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin E, ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions
    (undefinedOnBranchCutsOf rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex) rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.result
  intro env hc t hF
  have h := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  simp only [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hc
  read_rule at hc
  have hb := hc
  have hBody := h.mono fun _ hv => hv.1
  let K := PowerDerivativeLaws.complexWithHeads E
  have hc0 : (-1 : ℂ) - 1 ∉ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ v in 𝓝 t, -1 + (env "d" * v ^ 2) - 1 ∈ Complex.slitPlane := by
    have hsrc := hBody
    simp only [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate] at hsrc
    read_rule at hsrc
    simp only [K.pow_two] at hsrc
    exact hsrc.mono fun _ hv => hv.1.2
  have hd := (quadratic_arccosh_nonzero hc0 hh.self_of_nhds).1
  have hD : ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) ∈ Complex.slitPlane :=
    h.mono fun _ hv => (hv.2 _ (by simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart])).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  have hShi := Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  have hChi := Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  refine rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K (HalfPowerDerivativeLaws.complex E)
    hShi hChi (fun _ => trivial) env t hb hd ?_ ?_
  · exact hBody
  · read_rule at hD
    simpa only [K.pow_neg_one, K.pow_two, mul_inv_rev, mul_comm (2 : ℂ)⁻¹] using hD

/-- The new chart contains `a=2+i`, `b=d=1`, `x=2`, without a real shift. -/
theorem rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_instance :
    let r := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList []
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P shiftedArccoshSample c) ∧
      DefinedWithPowers I P (Function.update shiftedArccoshSample "x" 2) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  read_rule
  let K := PowerDerivativeLaws.complexWithHeads (HeadInterpretation.ofList [])
  have h := shiftedArccoshSample_domain (y := 3) (by norm_num)
  simp only [K.pow_neg_one, K.pow_two]
  push_cast at h
  norm_num [shiftedArccoshSample]
  exact ⟨⟨h.1, Or.inl h.2.1⟩, h.1, by rw [one_div]; exact h.2.2⟩

/-- The written rule with no restriction on the shift, off the CoshIntegral cut. -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart : CalculusRule := { rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
  excluded := []
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads : List HeadSemantics := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads

private theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.x rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex := by
  refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
  simp only [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.not_mem_nil] at hc hF ⊢
  read_rule at hc hF ⊢
  have hb := hc
  exact shifted_arccosh_eventually_nonzero_deriv hb
    (by norm_num [Complex.mem_slitPlane_iff] : (1 : ℂ) - 1 ∉ Complex.slitPlane)
    (hF.mono fun _ h => h.1)

/-- Correct on the exact local cut domain of the displayed result. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_holds_complex :
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
    rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ?_⟩
  refine ⟨rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin E, ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions
    (undefinedOnBranchCutsOf rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex) rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.result
  intro env hc t hF
  have h := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  simp only [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hc
  read_rule at hc
  have hb := hc
  have hBody := h.mono fun _ hv => hv.1
  let K := PowerDerivativeLaws.complexWithHeads E
  have hc0 : (1 : ℂ) - 1 ∉ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ v in 𝓝 t, 1 + (env "d" * v ^ 2) - 1 ∈ Complex.slitPlane := by
    have hsrc := hBody
    simp only [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate] at hsrc
    read_rule at hsrc
    simp only [K.pow_two] at hsrc
    exact hsrc.mono fun _ hv => hv.1.1.2
  have hd := (quadratic_arccosh_nonzero hc0 hh.self_of_nhds).1
  have hD : ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) ∈ Complex.slitPlane :=
    h.mono fun _ hv => (hv.2 _ (by simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart])).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  have hShi := Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  have hChi := Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  refine rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K (HalfPowerDerivativeLaws.complex E)
    hShi hChi (fun _ => trivial) env t hb hd ?_ ?_
  · filter_upwards [hBody, hh] with v hv hy
    refine ⟨hv, ?_⟩
    simp only [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    read_rule
    exact (quadratic_arccosh_nonzero hc0 hy).2
  · read_rule at hD
    simpa only [K.pow_neg_one, K.pow_two, mul_inv_rev, mul_comm (2 : ℂ)⁻¹] using hD

/-- The new chart contains `a=2+i`, `b=d=1`, `x=2`, without a real shift. -/
theorem rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_instance :
    let r := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList []
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P shiftedArccoshSample c) ∧
      DefinedWithPowers I P (Function.update shiftedArccoshSample "x" 2) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  read_rule
  let K := PowerDerivativeLaws.complexWithHeads (HeadInterpretation.ofList [])
  have h := shiftedArccoshSample_domain (y := 5) (by norm_num)
  simp only [K.pow_neg_one, K.pow_two]
  push_cast at h
  norm_num [shiftedArccoshSample]
  exact ⟨⟨h.1, Or.inl h.2.1⟩, h.1, by rw [one_div]; exact h.2.2⟩

/-- The written rule with no restriction on the shift, off the CoshIntegral cut. -/
def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart : CalculusRule := { rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15"
  excluded := []
  offCutComplex := [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads : List HeadSemantics := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads

private theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.x rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex := by
  refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
  simp only [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.not_mem_nil] at hc hF ⊢
  read_rule at hc hF ⊢
  have hb := hc
  exact shifted_arccosh_eventually_nonzero_deriv hb
    (by norm_num [Complex.mem_slitPlane_iff] : (-1 : ℂ) - 1 ∉ Complex.slitPlane)
    (hF.mono fun _ h => h.1)

/-- Correct on the exact local cut domain of the displayed result. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_holds_complex :
    rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.HoldsForAllExponentsWithHeads rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads,
    rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => ?_⟩
  refine ⟨rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_thin E, ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.conditions
    (undefinedOnBranchCutsOf rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.body rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.offCutComplex) rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.result
  intro env hc t hF
  have h := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  simp only [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hc
  read_rule at hc
  have hb := hc
  have hBody := h.mono fun _ hv => hv.1
  let K := PowerDerivativeLaws.complexWithHeads E
  have hc0 : (-1 : ℂ) - 1 ∉ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ v in 𝓝 t, -1 + (env "d" * v ^ 2) - 1 ∈ Complex.slitPlane := by
    have hsrc := hBody
    simp only [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate] at hsrc
    read_rule at hsrc
    simp only [K.pow_two] at hsrc
    exact hsrc.mono fun _ hv => hv.1.1.2
  have hd := (quadratic_arccosh_nonzero hc0 hh.self_of_nhds).1
  have hD : ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) ∈ Complex.slitPlane :=
    h.mono fun _ hv => (hv.2 _ (by simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart])).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  have hShi := Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  have hChi := Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by
    simp [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]))
  refine rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate_on_chart K (HalfPowerDerivativeLaws.complex E)
    hShi hChi (fun _ => trivial) env t hb hd ?_ ?_
  · exact hBody
  · read_rule at hD
    simpa only [K.pow_neg_one, K.pow_two, mul_inv_rev, mul_comm (2 : ℂ)⁻¹] using hD

/-- The new chart contains `a=2+i`, `b=d=1`, `x=2`, without a real shift. -/
theorem rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart_instance :
    let r := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList []
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P shiftedArccoshSample c) ∧
      DefinedWithPowers I P (Function.update shiftedArccoshSample "x" 2) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormOnCoshIntegralChart, rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  read_rule
  let K := PowerDerivativeLaws.complexWithHeads (HeadInterpretation.ofList [])
  have h := shiftedArccoshSample_domain (y := 3) (by norm_num)
  simp only [K.pow_neg_one, K.pow_two]
  push_cast at h
  norm_num [shiftedArccoshSample]
  exact ⟨⟨h.1, Or.inl h.2.1⟩, h.1, by rw [one_div]; exact h.2.2⟩

end OSR.Rubi
