module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules004To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_03_07.tangent_partial_fraction_identity {a b θ : ℝ} (hab : a ≠ b) (hc : Real.cos θ ≠ 0)
    (hd : a + b * Real.tan θ ^ 2 ≠ 0) :
    (1 : ℝ) * (a + -b)⁻¹ + (-(b * (a + -b)⁻¹)) *
      ((Real.cos θ)⁻¹ ^ 2 * (a + b * Real.tan θ ^ 2)⁻¹) =
      (a + b * Real.tan θ ^ 2)⁻¹ := by
  have hp : a + -b ≠ 0 := sub_ne_zero.mpr hab
  have ht : Real.tan θ ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
  field_simp
  linear_combination b * ht + b * Real.sin_sq_add_cos_sq θ

theorem rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction_holds_real_integer_exponents : rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction.Holds .real := by
  intro env guards t source
  have hab : env "a" ≠ env "b" := (guards _ (show (Condition.ne (.var "a") (.var "b")) ∈ rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction.conditions by simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction])).2.2
  have hp : env "a" + -env "b" ≠ 0 := sub_ne_zero.mpr hab
  have pt := source.self_of_nhds
  simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.real] at pt
  constructor
  · intro j hj
    simp only [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.real] using hv
  · intro Φ hpΦ
    have d := hpΦ rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction.integrals[0]! (by simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction])
    simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, eval, FieldInterpretation.real, RealFunctions.sec] at d
    constructor
    · filter_upwards with v
      simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hp]
    · have h := ((hasDerivAt_id' t).mul_const (env "a" + -env "b")⁻¹).add
        (d.const_mul (-(env "b" * (env "a" + -env "b")⁻¹)))
      have hs := Section04_03_07.tangent_partial_fraction_identity hab pt.1 pt.2
      rw [inv_pow] at hs
      rw [hs] at h
      convert h using 1
      · ext v
        simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, eval, FieldInterpretation.real, assignmentWithIntegralValues]
      · simp [rubi04_03_07Rule004OneOverQuadraticBinomialInTanReduction, eval, FieldInterpretation.real]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.7 #4: rewriting as the same integral. -/
theorem rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.conditions
      rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.body rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.result
      rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated_holds_real : rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated_holds_complex : rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_07Rule006PowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #6: rewriting as the same integral. -/
theorem rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.conditions
      rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.body rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.result
      rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated_holds_real : rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated_holds_complex : rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_07Rule012SinPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #9: rewriting as the same integral. -/
theorem rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.conditions
      rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.body rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.result
      rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated_holds_real : rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated_holds_complex : rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_07Rule016TanPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #13: rewriting as the same integral. -/
theorem rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.conditions
      rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.body rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.result
      rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated_holds_real : rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated_holds_complex : rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_07Rule024SecPowerTimesPowerOfBinomialInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
