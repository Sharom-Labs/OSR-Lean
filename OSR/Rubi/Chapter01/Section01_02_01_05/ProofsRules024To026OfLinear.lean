module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.6 #14: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.body rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.result
      rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #15: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.body rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.result
      rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #16: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.conditions
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.body rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.result
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_real : rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_complex : rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
