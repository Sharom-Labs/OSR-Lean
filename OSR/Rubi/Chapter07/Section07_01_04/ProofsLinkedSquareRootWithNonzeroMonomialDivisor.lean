module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # The linked square-root recurrence for any nonzero monomial divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The linked square-root recurrence only divides by the monomial's raised exponent. -/
def rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction with
    id := "integration.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor"
    description := "Use the linked square-root recurrence for any nonzero monomial divisor"
    conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.conditions
      rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.body rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.result
      rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor, rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hm⟩ := hcs
  subst he1
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := hm
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2)
    hbc.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h1).fun_neg)).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42]
  field_simp
  grind

theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_real : rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
