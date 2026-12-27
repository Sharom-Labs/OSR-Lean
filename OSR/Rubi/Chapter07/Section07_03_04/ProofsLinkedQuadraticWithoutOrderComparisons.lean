module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Linked quadratic and inverse tangent powers without order comparisons -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem linked_quadratic (c d x : 𝕜) :
    d + (-(c ^ 2 * d)) * x ^ 2 = d * (1 + (-(c ^ 2 * x ^ 2))) := by ring

private theorem shifted_quadratic (c x : 𝕜) :
    1 + (-(c * x) ^ 2) = 1 + (-(c ^ 2 * x ^ 2)) := by ring

variable [CharZero 𝕜]

/-- Keep the quadratic relation and the nonzero divisors, not the recursion order. -/
def rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "q") (.int 1))) (.int 0)] }

private theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn2, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn3 : d ≠ 0 := by
    rintro rfl
    exact hba0 (by simp)
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  have hqSq : (q + 1) ^ 2 ≠ 0 := pow_ne_zero _ hn4
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  simp only [linked_quadratic, shifted_quadratic] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- The same identity for the other source occurrence, retaining its identifier. -/
def rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction.legacyId
    provenance := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction.provenance }

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_real :
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_complex :
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Keep the quadratic relation and the nonzero divisors, not the recursion order. -/
def rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "q") (.int 1))) (.int 0)] }

private theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn2, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn3 : d ≠ 0 := by
    rintro rfl
    exact hba0 (by simp)
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  have hqSq : (q + 1) ^ 2 ≠ 0 := pow_ne_zero _ hn4
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  simp only [linked_quadratic, shifted_quadratic] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- The same identity for the other source occurrence, retaining its identifier. -/
def rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.legacyId
    provenance := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.provenance }

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons_holds_real :
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons_holds_complex :
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Keep the quadratic relation and the nonzero divisors, not the recursion order. -/
def rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "q") (.int 1))) (.int 0)] }

private theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn2, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn3 : d ≠ 0 := by
    rintro rfl
    exact hba0 (by simp)
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬q + 1 = 0 := by grind
  have hcCube : c ^ 3 ≠ 0 := pow_ne_zero _ hn2
  have hg3 : ¬c = 0 := by grind
  have hqSq : (q + 1) ^ 2 ≠ 0 := pow_ne_zero _ hn4
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  simp only [linked_quadratic, shifted_quadratic] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- The same identity for the other source occurrence, retaining its identifier. -/
def rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReduction.legacyId
    provenance := rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReduction.provenance }

theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_real :
    rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_complex :
    rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

end OSR.Rubi
