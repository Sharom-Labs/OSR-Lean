module

public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRule019TwoPowersOfLinearInTanTimesLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules015To018OfLinearInTan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)

/-- The formula on the domain of the identity and its written scales. -/
def rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionNondegenerate with
  id := "integration.rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):4"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionNondegenerate, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hn6 : b * f * (m + 1) * (a ^ 2 + b ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hn3 hn4) hn5) hn2
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionNondegenerate, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionNondegenerate, rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The formula on the domain of the identity and its written scales. -/
def rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate with
  id := "integration.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m:18"
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
 :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5, hg2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  clear hn3 hn4 hn5 hg1 hg2 hb20
  grind

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The formula on the domain of the identity and its written scales. -/
def rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate with
  id := "integration.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):18"
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hn7 : d * f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hn4 hn5) hn6) hn3
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn3 hn4 hn5 hn6 hn7 hb20 hb40
  grind

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s ∈ (["a", "b", "d", "f", "m"] : List String) then 1 else if s = "c" then 2 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
