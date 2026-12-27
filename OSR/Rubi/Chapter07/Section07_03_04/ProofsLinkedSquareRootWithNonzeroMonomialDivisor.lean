module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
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
def rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor"
    description := "Use the linked square-root recurrence for any nonzero monomial divisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.conditions
      rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.body rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.result
      rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor, rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hm⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := hm
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_off_all_cuts : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_off_all_cuts

/-- The same linked square-root recurrence for the other source occurrence. -/
def rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor with
    id := "integration.rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor"
    legacyId := rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.legacyId
    provenance := rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.provenance }

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor_holds_real : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_real

theorem rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule099XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroMonomialDivisor_holds_off_all_cuts

end OSR.Rubi
