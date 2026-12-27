module

public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule001WithLinearPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! # Affine weighted logarithms with arbitrary weight order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR.Calculus in
/-- The recurrence needs only its proportionality relations and written divisors over the reals. -/
def rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder : CalculusRule :=
  { rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate with
    id := "integration.rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0)] }

/-- Over ℂ, the derivative of the varying logarithm is taken off its cut. -/
def rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart : CalculusRule :=
  { rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder with
    id := "integration.rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
    offCutComplex := [(.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
       .ne (.var "n") (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.conditions
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.body rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.result
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.integrals := by
  intro env hcs t hF
  simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, he2, ⟨hn2, hn3⟩, hn5⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hn4 : b ≠ 0 := by
    intro hb
    have hab : a ≠ 0 := by simpa [hb] using left_ne_zero_of_mul hbc0
    apply mul_ne_zero hab hn2
    linear_combination -he1 + f*hb
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => (a + b * v) * (c + d * v)⁻¹) hbc.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hbb0))).const_mul _)).const_mul
    _).const_add _)).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W1 at *
  generalize P.pow (f + g * t) (m + 1) = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (a + b * t) * (c + d * t)⁻¹ = z3 at *
  obtain rfl : f = a * g * b⁻¹ := by field_simp; linear_combination he1
  obtain rfl : h = c * i * d⁻¹ := by field_simp; linear_combination he2
  have hab : a + t * b ≠ 0 := by
    rw [mul_comm t b]
    exact left_ne_zero_of_mul hbc0
  have hab' : a + b * t ≠ 0 := left_ne_zero_of_mul hbc0
  have hee : e ≠ 0 := left_ne_zero_of_mul hbd0
  have hWW : W1 ≠ 0 := right_ne_zero_of_mul hbd0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

end

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder_holds_real : rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.HoldsForAllExponents .real :=
  rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder_holds_of_laws _ _ PowerDerivativeLaws.real LogDerivativeLaws.real

def rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.heads : List HeadSemantics := []

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart_holds_complex : rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.HoldsForAllExponentsWithHeads rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.heads])
      (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hc =>
        rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
          (LogDerivativeLaws.complex_away_from_log_cut E) env fun d hd =>
            hc d (List.mem_append_left _ hd)

/-- Both affine factors are positive near zero, with weight order `-5/2`. -/
def affineWeightSample {K : Type} [Field K] (n : K) (s : String) : K :=
  if s = "c" ∨ s = "h" then 2 else if s = "m" then -(5/2) else
  if s = "n" then n else if s = "B" then 0 else 1

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder_instance_real :
    (∀ c ∈ rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.conditions, ConditionHoldsWithPowers
      FieldInterpretation.real PowerExtension.real (affineWeightSample 0) c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (affineWeightSample 0) "x" x) rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder.body := by
  have h (a : ℝ) (ha : 0 < a) : ∀ᶠ x : ℝ in 𝓝 0, 0 < a+x := by
    exact (show ContinuousAt (fun x : ℝ => a+x) 0 by fun_prop).eventually
      (by simpa only [add_zero] using (lt_mem_nhds ha : ∀ᶠ y : ℝ in 𝓝 a, 0 < y))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder, affineWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real]
  · filter_upwards [h 1 (by norm_num), h 2 (by norm_num)] with x hx hy
    norm_num [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, affineWeightSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Real.rpow_neg_one, Real.rpow_zero, hx, hx.ne', hy, hy.ne', inv_pos.mpr hy]

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart_instance_complex :
    (∀ c ∈ rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.conditions, ConditionHoldsWithPrincipalValues
      FieldInterpretation.complex PowerExtension.complex .complex (affineWeightSample 1) c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.varyingVariables (Function.update (affineWeightSample 1) "x" x)
      (undefinedOnBranchCutsOf rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.body rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart.offCutComplex) := by
  have h₁ : ∀ᶠ x : ℂ in 𝓝 0, (1+x) ∈ Complex.slitPlane := by
    apply (show ContinuousAt (fun x : ℂ => 1+x) 0 by fun_prop).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    norm_num [Complex.mem_slitPlane_iff]
  have h₂ : ∀ᶠ x : ℂ in 𝓝 0, (2+x) ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => 2+x) 0 by fun_prop).eventually_ne (by norm_num)
  have h₃ : ∀ᶠ x : ℂ in 𝓝 0, ((1+x)*(2+x)⁻¹) ∈ Complex.slitPlane := by
    apply (((continuous_const.add continuous_id).continuousAt (x := (0 : ℂ))).mul
      (((continuous_const.add continuous_id).continuousAt (x := (0 : ℂ))).inv₀ (show (2 : ℂ)+0 ≠ 0 by norm_num))).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    norm_num [Complex.mem_slitPlane_iff, Complex.inv_re]
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder, affineWeightSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, FieldInterpretation.complex, evalWithPowers]
  · filter_upwards [h₁, h₂, h₃] with x hx hy hz
    norm_num [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrderOnMovingChart, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionAtAnyWeightOrder, rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, affineWeightSample, undefinedOnBranchCutsOf,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      Complex.cpow_one, Complex.cpow_neg_one, hx, hy, hz, Complex.slitPlane_ne_zero hz]

end OSR.Rubi
