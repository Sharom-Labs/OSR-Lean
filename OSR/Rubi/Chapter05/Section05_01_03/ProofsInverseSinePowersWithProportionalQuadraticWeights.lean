module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseSinePowerShift

@[expose] public section
noncomputable section

/-! # Power reductions with proportional quadratic weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics : CalculusRule := { rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction with
  id := "integration.rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:9"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.conditions
      rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.body rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.result
      rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics, rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  obtain ⟨hbbr3, hroot, hshift⟩ := inverse_sine_power_shift_data I P K ic .arcsin hbb hbc (-1)
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := hroot.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) := by simpa using hshift
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1).fun_neg)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics_holds_real : rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.HoldsForAllExponents .real :=
  rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics_holds_complex : rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics : CalculusRule := { rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction with
  id := "integration.rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:10"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.conditions
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.body rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.result
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics, rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hD := hbb.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbbr3, hroot, hshift⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbc (-1)
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := hroot.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) := by simpa using hshift
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics_holds_real : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.HoldsForAllExponents .real :=
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics_holds_complex : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

def rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics : CalculusRule := { rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:9"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.conditions
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.body rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.result
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics, rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  obtain ⟨hbar5, hroot, hshift⟩ := inverse_sine_power_shift_data I P K ic .arcsin hba hbb (-1)
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := hroot.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) := by simpa using hshift
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_real : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.HoldsForAllExponents .real :=
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_complex : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex

def rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics : CalculusRule := { rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:10"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.conditions
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.body rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.result
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics, rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hD := hba.mono fun x h => (ic.arccos_iff _).1 h
  obtain ⟨hbar5, hroot, hshift⟩ := inverse_sine_power_shift_data I P K ic .arccos hD hbb (-1)
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := hroot.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) := by simpa using hshift
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add ((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_real : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.HoldsForAllExponents .real :=
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_complex : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReductionWithProportionalQuadratics_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex

end OSR.Rubi
