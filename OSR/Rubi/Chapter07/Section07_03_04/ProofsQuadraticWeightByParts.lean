module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Integration by parts with a proportional quadratic and an inverse hyperbolic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem quadratic_weight_by_parts {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {e c q p b t : 𝕜} {Q T J : 𝕜 → 𝕜}
    (he : e ≠ 0) (hc : c ≠ 0) (hq : q + 1 ≠ 0)
    (hQ : P.powDefined (Q t) q) (hT : P.powDefined (T t) p)
    (dQ : HasDerivAt Q (2 * e * t) t) (dT : HasDerivAt T (-(b * e) / (c * Q t)) t)
    (dJ : HasDerivAt J (P.pow (Q t) q * P.pow (T t) (p + (-1))) t) :
    HasDerivAt (fun x => P.pow (Q x) (q + 1) * P.pow (T x) p * (2 * e * (q + 1))⁻¹ +
      b * p * (2 * c * (q + 1))⁻¹ * J x) (t * P.pow (Q t) q * P.pow (T t) p) t := by
  have hQ0 := K.ne_zero _ _ hQ
  have hT0 := K.ne_zero _ _ hT
  have hQ' : P.powDefined (Q t) (q + 1) := K.defined_of_eq_add_int 1 hQ (by push_cast; ring)
  have eQ : P.pow (Q t) (q + 1) = P.pow (Q t) q * Q t := by
    simpa only [pow_one] using K.pow_eq_pow_mul_of_eq_add_nat hQ0 (q + 1) q 1 (by push_cast; ring)
  have eT : P.pow (T t) p = P.pow (T t) (p + (-1)) * T t := by
    simpa only [pow_one] using K.pow_eq_pow_mul_of_eq_add_nat hT0 p (p + (-1)) 1 (by push_cast; ring)
  refine ((((K.hasDerivAt_comp_div hQ' dQ).fun_mul (K.hasDerivAt_comp_div hT dT)).mul_const _).fun_add
    (dJ.const_mul _)).congr_deriv ?_
  rw [eQ, eT]
  field_simp
  ring

def quadraticWeightByPartsConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
   .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]

def quadraticWeightByPartsReciprocalConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
   .ne (.app2 .add (.var "q") (.int 1)) (.int 0)]

/-- The order of the inverse hyperbolic power does not enter the denominator. -/
def rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest : CalculusRule := { rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
  id := "integration.rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest"
  description := "Integrate the differentiated quadratic by parts at every defined order"
  conditions := quadraticWeightByPartsConditions }

private theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.conditions
      rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.body rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.result rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest, rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, quadraticWeightByPartsConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hQ, hArc, hT⟩ := hF
  obtain ⟨hEq, he, hq⟩ := hcs
  have hrel : e = -(c ^ 2 * d) := by linear_combination hEq
  have hc : c ≠ 0 := by intro h; apply he; simp [hrel, h]
  have hd0 : d ≠ 0 := by intro h; apply he; simp [hrel, h]
  have hT' : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x))) (p + (-1)) :=
    hT.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hQ' : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dQ : HasDerivAt (fun x => d + e * x ^ 2) (2 * e * t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d) using 1; ring
  have dT : HasDerivAt (fun x => a + b * I.fn UnaryOperation.arctanh ((c * x)))
      (-(b * e) / (c * (d + e * t ^ 2))) t := by
    have harc := ic.hasDerivAt_arctanh _ hArc.self_of_nhds
    have hd := (hasDerivAt_fun_comp (f := fun x => c * x) harc
      ((hasDerivAt_id' t).const_mul c)).const_mul b |>.const_add a
    refine hd.congr_deriv ?_
    have hden := ic.arctanh_ne _ hArc.self_of_nhds
    rw [hrel]
    field_simp
  exact quadratic_weight_by_parts K he hc hq hQ.self_of_nhds hT.self_of_nhds dQ dT hJ

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_real :
    rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_complex :
    rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- The list copy has the same integral and the same required conditions. -/
def rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest : CalculusRule := { rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest"
  description := "Integrate the differentiated quadratic by parts at every defined order"
  conditions := quadraticWeightByPartsConditions }

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest_holds_real :
    rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest_holds_complex :
    rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- The order of the inverse hyperbolic power does not enter the denominator. -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest : CalculusRule := { rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
  id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest"
  description := "Integrate the differentiated quadratic by parts at every defined order"
  conditions := quadraticWeightByPartsReciprocalConditions }

private theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.conditions
      rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.body rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.result rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, quadraticWeightByPartsReciprocalConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hQ, ⟨hInv, hArc⟩, hT⟩ := hF
  obtain ⟨hEq, hq⟩ := hcs
  have hrel : e = -(c ^ 2 * d) := by linear_combination hEq
  have hc : c ≠ 0 := (hInv.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h).1
  have he : e ≠ 0 := by
    intro h
    have hd : d ≠ 0 := by simpa [h] using K.ne_zero _ _ hQ.self_of_nhds
    exact (mul_ne_zero (pow_ne_zero 2 hc) hd) (by simpa [h] using hEq)
  have hd0 : d ≠ 0 := by intro h; apply he; simp [hrel, h]
  have hT' : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hT.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hQ' : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dQ : HasDerivAt (fun x => d + e * x ^ 2) (2 * e * t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d) using 1; ring
  have dT : HasDerivAt (fun x => a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹))
      (-(b * e) / (c * (d + e * t ^ 2))) t := by
    obtain ⟨hc₁, ht₁⟩ := hInv.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hInv0 : c * t ≠ 0 := mul_ne_zero hc₁ ht₁
    have harc := ic.hasDerivAt_arctanh _ hArc.self_of_nhds
    have hd := (hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) harc
      (((hasDerivAt_id' t).const_mul c).fun_inv hInv0)).const_mul b |>.const_add a
    refine hd.congr_deriv ?_
    have hden := ic.arctanh_ne _ hArc.self_of_nhds
    rw [hrel]
    field_simp
    rw [show 1 + -(c ^ 2 * t ^ 2) = -(c ^ 2 * t ^ 2 + -1) by ring, div_neg]
  exact quadratic_weight_by_parts K he hc hq hQ.self_of_nhds hT.self_of_nhds dQ dT hJ

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_real :
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_complex :
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- The list copy has the same integral and the same required conditions. -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest : CalculusRule := { rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest"
  description := "Integrate the differentiated quadratic by parts at every defined order"
  conditions := quadraticWeightByPartsReciprocalConditions }

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest_holds_real :
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest_holds_complex :
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

private theorem artanh_half_pos_for_quadratic_weight : 0 < Real.artanh (1 / 2) := by
  rw [Real.artanh_eq_half_log (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)]
  norm_num
  positivity

def quadraticWeightArctanhSample : String → ℝ
  | "d" => 2
  | "e" => -(2)
  | "p" => -1
  | "q" => 0
  | _ => 1

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArctanhSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArctanhSample "x" (1 / 2)) rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.body ∧
    (∀ i ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArctanhSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArctanhSample c) := by
  norm_num [rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTest, rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, quadraticWeightArctanhSample, quadraticWeightByPartsConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  have h := artanh_half_pos_for_quadratic_weight
  exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

theorem rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArctanhSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArctanhSample "x" (1 / 2)) rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest.body ∧
    (∀ i ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArctanhSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArctanhSample c) := by
  norm_num [rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTest, rubi07_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, quadraticWeightArctanhSample, quadraticWeightByPartsConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  have h := artanh_half_pos_for_quadratic_weight
  exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

def quadraticWeightArccothSample : String → ℝ
  | "d" => -2
  | "e" => -(-2)
  | "p" => -1
  | "q" => 0
  | _ => 1

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArccothSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArccothSample "x" 2) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.body ∧
    (∀ i ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArccothSample "x" 2) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArccothSample c) := by
  norm_num [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTest, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, quadraticWeightArccothSample, quadraticWeightByPartsReciprocalConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  have h := artanh_half_pos_for_quadratic_weight
  exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArccothSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArccothSample "x" 2) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest.body ∧
    (∀ i ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticWeightArccothSample "x" 2) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticWeightArccothSample c) := by
  norm_num [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01WithoutOrderTest, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, quadraticWeightArccothSample, quadraticWeightByPartsReciprocalConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  have h := artanh_half_pos_for_quadratic_weight
  exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

end OSR.Rubi
