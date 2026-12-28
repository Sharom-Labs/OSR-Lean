module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #5: the power shifts use only the written divisors. -/
def rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy with
  id := "integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5"
  conditions := [.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.conditions
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.body
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.result rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb2.self_of_nhds
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v)) hb3m.self_of_nhds
    (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb30]
  generalize P.pow (b * I.tan (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  generalize I.tan (e + f * t) = tn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * tn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  clear hn1 hn2 hb10 hb30
  grind

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_real : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_off_all_cuts : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "n" then 0 else if s ∈ (["b", "c", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.tan_pi_div_four, hcos]

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "e" then (Real.pi / 4 : ℝ) else if s = "n" then 0 else if s ∈ (["b", "c", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have htan : Complex.tan ((Real.pi / 4 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos, Complex.ofReal_ne_zero, Real.cos_pi_div_four]
    positivity
  push_cast at htan hcos
  norm_num [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyWithWrittenDivisors, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, htan, hcos, Complex.one_mem_slitPlane]

/-- #6: the power shifts use only the written divisors. -/
def rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule006LinearPowerTimesTanPowerReduction with
  id := "integration.rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:6"
  conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.conditions
      rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.body
        rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.result
      rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hg2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_real : rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.HoldsOffAllCuts
  .complex :=
  rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_complex : rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "n" then 2 else if s ∈ (["b", "c", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.tan_pi_div_four, hcos]

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "e" then (Real.pi / 4 : ℝ) else if s = "n" then 2 else if s ∈ (["b", "c", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have htan : Complex.tan ((Real.pi / 4 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos, Complex.ofReal_ne_zero, Real.cos_pi_div_four]
    positivity
  push_cast at htan hcos
  norm_num [rubi04_03_10Rule006LinearPowerTimesTanPowerReductionWithWrittenDivisors, rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, htan, hcos, Complex.one_mem_slitPlane]

end OSR.Rubi
