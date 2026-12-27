module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Inverse hyperbolic recurrences with linked monomial and quadratic orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem shift_monomial_quadratic_derivatives {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {d e f m q t : 𝕜}
    (hmq : m + 2 * q + 2 = 0)
    (hM : P.powDefined (f * t) m) (hQ : P.powDefined (d + e * t ^ 2) q) :
    let Q := fun x : 𝕜 => d + e * x ^ 2
    let A := fun x : 𝕜 => P.pow (f * x) m * P.pow (Q x) (q + 1)
    let B := fun x : 𝕜 => f * P.pow (f * x) (m + (-1)) * P.pow (Q x) (q + 1)
    let S := P.pow (f * t) m * P.pow (Q t) q
    A t = S * Q t ∧ B t = S * Q t / t ∧
      HasDerivAt A (S * (m * d) / t) t ∧
      HasDerivAt B (S * (m * d - Q t) / t ^ 2) t ∧
      f ^ 2 * P.pow (f * t) (m + (-2)) * P.pow (Q t) (q + 1) = S * Q t / t ^ 2 := by
  have hM0 := K.ne_zero _ _ hM
  have hf := left_ne_zero_of_mul hM0
  have ht := right_ne_zero_of_mul hM0
  have hQ0 := K.ne_zero _ _ hQ
  have hM' : P.powDefined (f * t) (m + (-1)) := K.defined_of_eq_add_int (-1) hM (by push_cast; ring)
  have hQ' : P.powDefined (d + e * t ^ 2) (q + 1) := K.defined_of_eq_add_int 1 hQ (by push_cast; ring)
  have qstep : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) := by
    simpa only [pow_one] using K.pow_eq_pow_mul_of_eq_add_nat hQ0 (q + 1) q 1 (by push_cast; ring)
  have mstep : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) := by
    apply (eq_div_iff hM0).2
    symm
    simpa only [pow_one] using K.pow_eq_pow_mul_of_eq_add_nat hM0 m (m + (-1)) 1 (by push_cast; ring)
  have mstep₂ : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hM0)).2 (K.pow_eq_pow_mul_of_eq_add_nat hM0 m (m + (-2)) 2
      (by push_cast; ring)).symm
  have dhQ : HasDerivAt (fun x => d + e * x ^ 2) (2 * e * t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d) using 1; ring
  have dhM := (hasDerivAt_id' t).const_mul f
  dsimp
  refine ⟨by rw [qstep]; ring, by rw [qstep, mstep]; field_simp, ?_, ?_, ?_⟩
  · apply ((K.hasDerivAt_comp_div hM dhM).fun_mul (K.hasDerivAt_comp_div hQ' dhQ)).congr_deriv
    rw [qstep]
    have hmq' : m = -2 * (q + 1) := by linear_combination hmq
    rw [hmq']
    generalize hZ : d + e * t ^ 2 = Z at hQ0 ⊢
    field_simp
    rw [← hZ]
    ring
  · apply (((K.hasDerivAt_comp_div hM' dhM).const_mul f).fun_mul (K.hasDerivAt_comp_div hQ' dhQ)).congr_deriv
    rw [qstep, mstep]
    -- Rewrite the coefficient alone: the unshifted power must remain at order m.
    generalize P.pow (f * t) m = V
    have hmq' : m = -2 * (q + 1) := by linear_combination hmq
    rw [hmq']
    generalize hZ : d + e * t ^ 2 = Z at hQ0 ⊢
    field_simp
    rw [← hZ]
    ring
  · rw [qstep, mstep₂]
    field_simp

omit [CharZero 𝕜] in
private theorem direct_inverse_weight_derivative {I : FieldInterpretation 𝕜}
    (ic : InverseFunctionDerivativeLaws I) {a b c d e t : 𝕜}
    (he : e = -(c ^ 2 * d)) (hd : d ≠ 0) (h : I.fnDefined .arctanh (c * t)) :
    HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)) (b * c * d / (d + e * t ^ 2)) t := by
  have hz := ic.arctanh_ne _ h
  apply (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ h)
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a).congr_deriv
  rw [he]
  field_simp

omit [CharZero 𝕜] in
private theorem reciprocal_inverse_weight_derivative {I : FieldInterpretation 𝕜}
    (ic : InverseFunctionDerivativeLaws I) {a b c d e t : 𝕜}
    (he : e = -(c ^ 2 * d)) (hd : d ≠ 0) (hc : c * t ≠ 0) (h : I.fnDefined .arctanh (c * t)⁻¹) :
    HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)⁻¹) (b * c * d / (d + e * t ^ 2)) t := by
  have hz := ic.arctanh_ne _ h
  apply (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ h)
    (((hasDerivAt_id' t).const_mul c).fun_inv hc)).const_mul b).const_add a).congr_deriv
  rw [he]
  rw [show 1 + -(c * t)⁻¹ ^ 2 = (c ^ 2 * t ^ 2 - 1) / (c ^ 2 * t ^ 2) by
    have ht := right_ne_zero_of_mul hc
    have hcn := left_ne_zero_of_mul hc
    field_simp; ring]
  have hct : c ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul hc))
    (pow_ne_zero 2 (right_ne_zero_of_mul hc))
  have hden : c ^ 2 * t ^ 2 - 1 ≠ 0 := by
    intro hden
    apply hz
    rw [sub_eq_add_neg, show 1 + -(c * t)⁻¹ ^ 2 = (c ^ 2 * t ^ 2 - 1) / (c ^ 2 * t ^ 2) by
      have ht := right_ne_zero_of_mul hc
      have hcn := left_ne_zero_of_mul hc
      field_simp; ring, hden, zero_div]
  rw [show d + -(c ^ 2 * d) * t ^ 2 = -(d * (c ^ 2 * t ^ 2 - 1)) by ring]
  have ht := right_ne_zero_of_mul hc
  field_simp

private theorem linear_weight_recurrence {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {b c d e f m q t : 𝕜} {T J : 𝕜 → 𝕜}
    (he : e = -(c ^ 2 * d)) (hmq : m + 2 * q + 2 = 0) (hc : c ≠ 0) (hd : d ≠ 0) (hm : m ≠ 0)
    (hM : P.powDefined (f * t) m) (hQ : P.powDefined (d + e * t ^ 2) q)
    (dT : HasDerivAt T (b * c * d / (d + e * t ^ 2)) t)
    (dJ : HasDerivAt J (P.pow (f * t) (m + (-2)) * P.pow (d + e * t ^ 2) (q + 1) * T t) t) :
    HasDerivAt (fun x =>
      -b * (P.pow (f * x) m * P.pow (d + e * x ^ 2) (q + 1)) * (c * d * m ^ 2)⁻¹ +
      (f * P.pow (f * x) (m + (-1)) * P.pow (d + e * x ^ 2) (q + 1)) * T x * (c ^ 2 * d * m)⁻¹ -
      f ^ 2 * (m + (-1)) * (c ^ 2 * d * m)⁻¹ * J x) (P.pow (f * t) m * P.pow (d + e * t ^ 2) q * T t) t := by
  obtain ⟨_, eB, dA, dB, eJ⟩ := shift_monomial_quadratic_derivatives K hmq hM hQ
  dsimp at eB dA dB eJ
  have hQ0 := K.ne_zero _ _ hQ
  have ht := right_ne_zero_of_mul (K.ne_zero _ _ hM)
  refine ((((dA.const_mul (-b)).mul_const _).fun_add ((dB.fun_mul dT).mul_const _)).fun_sub
    (dJ.const_mul _)).congr_deriv ?_
  rw [eB]
  have hJ : f ^ 2 * (m + (-1)) * (c ^ 2 * d * m)⁻¹ *
      (P.pow (f * t) (m + (-2)) * P.pow (d + e * t ^ 2) (q + 1) * T t) =
      (P.pow (f * t) m * P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) / t ^ 2) *
        ((m + (-1)) * (c ^ 2 * d * m)⁻¹ * T t) := by
    rw [← eJ]
    ring
  rw [hJ]
  generalize hZ : d + e * t ^ 2 = Z at hQ0 ⊢
  field_simp
  rw [← hZ, he]
  ring

private theorem power_weight_recurrence {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {b c d e f m q p t : 𝕜} {T J₁ J₂ : 𝕜 → 𝕜}
    (he : e = -(c ^ 2 * d)) (hmq : m + 2 * q + 2 = 0) (hc : c ≠ 0) (hd : d ≠ 0) (hm : m ≠ 0)
    (hM : P.powDefined (f * t) m) (hQ : P.powDefined (d + e * t ^ 2) q) (hT : P.powDefined (T t) p)
    (dT : HasDerivAt T (b * c * d / (d + e * t ^ 2)) t)
    (dJ₁ : HasDerivAt J₁ (P.pow (f * t) m * P.pow (d + e * t ^ 2) q * P.pow (T t) (p + (-2))) t)
    (dJ₂ : HasDerivAt J₂ (P.pow (f * t) (m + (-2)) * P.pow (d + e * t ^ 2) (q + 1) * P.pow (T t) p) t) :
    HasDerivAt (fun x =>
      -(b * p) * (P.pow (f * x) m * P.pow (d + e * x ^ 2) (q + 1)) * P.pow (T x) (p + (-1)) * (c * d * m ^ 2)⁻¹ +
      (f * P.pow (f * x) (m + (-1)) * P.pow (d + e * x ^ 2) (q + 1)) * P.pow (T x) p * (c ^ 2 * d * m)⁻¹ +
      b ^ 2 * p * (p + (-1)) * (m ^ 2)⁻¹ * J₁ x -
      f ^ 2 * (m + (-1)) * (c ^ 2 * d * m)⁻¹ * J₂ x) (P.pow (f * t) m * P.pow (d + e * t ^ 2) q * P.pow (T t) p) t := by
  obtain ⟨eA, eB, dA, dB, eJ⟩ := shift_monomial_quadratic_derivatives K hmq hM hQ
  dsimp at eA eB dA dB eJ
  have hQ0 := K.ne_zero _ _ hQ
  have hT0 := K.ne_zero _ _ hT
  have ht := right_ne_zero_of_mul (K.ne_zero _ _ hM)
  have hT' : P.powDefined (T t) (p + (-1)) := K.defined_of_eq_add_int (-1) hT (by push_cast; ring)
  have eT₁ : P.pow (T t) (p + (-1)) = P.pow (T t) p / T t := by
    apply (eq_div_iff hT0).2
    symm
    simpa only [pow_one] using K.pow_eq_pow_mul_of_eq_add_nat hT0 p (p + (-1)) 1 (by push_cast; ring)
  have eT₂ : P.pow (T t) (p + (-2)) = P.pow (T t) p / T t ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hT0)).2 (K.pow_eq_pow_mul_of_eq_add_nat hT0 p (p + (-2)) 2
      (by push_cast; ring)).symm
  refine ((((((dA.const_mul (-(b * p))).fun_mul (K.hasDerivAt_comp_div hT' dT)).mul_const _).fun_add
    ((dB.fun_mul (K.hasDerivAt_comp_div hT dT)).mul_const _)).fun_add (dJ₁.const_mul _)).fun_sub
    (dJ₂.const_mul _)).congr_deriv ?_
  rw [eA, eB, eT₁, eT₂]
  have hJ : f ^ 2 * (m + (-1)) * (c ^ 2 * d * m)⁻¹ *
      (P.pow (f * t) (m + (-2)) * P.pow (d + e * t ^ 2) (q + 1) * P.pow (T t) p) =
      (P.pow (f * t) m * P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) / t ^ 2) *
        ((m + (-1)) * (c ^ 2 * d * m)⁻¹ * P.pow (T t) p) := by
    rw [← eJ]
    ring
  rw [hJ]
  generalize hZ : d + e * t ^ 2 = Z at hQ0 ⊢
  field_simp
  rw [← hZ, he]
  ring

/-- Both recurrences require the same two algebraic relations and a nonzero order m. -/
def linkedQuadraticOrderConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
   .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
   .ne (.var "m") (.int 0)]

private theorem linked_quadratic_weight_pos : 0 < Real.artanh (1 / 2) := by
  rw [Real.artanh_eq_half_log (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)]
  norm_num
  positivity

/-- Witness for the direct argument, at q = 0. -/
def linkedQuadraticDirectSample : String → ℝ
  | "d" => 2
  | "m" | "e" => -2
  | "q" => 0
  | "p" => -1
  | _ => 1

/-- Witness for the reciprocal argument, at q = 0. -/
def linkedQuadraticReciprocalSample : String → ℝ
  | "e" => 2
  | "m" | "d" => -2
  | "q" => 0
  | "p" => -1
  | _ => 1

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests : CalculusRule := { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction with
  id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.conditions
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.body rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.result rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := linear_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds dT hJ
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  norm_num [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests : CalculusRule := { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.conditions
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.body rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.result rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := linear_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds dT hJ
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  norm_num [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests : CalculusRule := { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy with
  id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.conditions
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.body rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.result rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := linear_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds dT hJ
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  norm_num [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderTests, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests : CalculusRule := { rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction with
  id := "integration.rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions }

private theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.conditions
      rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.body rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.result rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests, rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction, linkedQuadraticOrderConditions, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression,
    Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, ⟨hInv, hArc⟩⟩ := hF
  obtain ⟨hEq, hmq, hm⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hn : c * t ≠ 0 := hInv.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hc := left_ne_zero_of_mul hn
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ => ⟨by tauto, ?_⟩⟩
  have dT := reciprocal_inverse_weight_derivative ic he hd hn hArc.self_of_nhds (a := a) (b := b)
  have h := linear_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds dT hJ
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_holds_real : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_holds_complex : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticReciprocalSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticReciprocalSample "x" 2) rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticReciprocalSample "x" 2) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticReciprocalSample c) := by
  norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderTests, rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction, linkedQuadraticReciprocalSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression,
    Section07_03_04.hyperbolicArctangentExpression]

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests : CalculusRule := { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
  id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.conditions
      rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.body rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.result rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc, hT⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hT₁ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-1)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hT₂ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-2)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ hJ₂ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := power_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds hT.self_of_nhds dT hJ hJ₂
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  have ha : 0 < 1 + Real.artanh (1 / 2) := by have := linked_quadratic_weight_pos; linarith
  norm_num [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  exact ⟨Or.inl ha, ⟨Or.inl ha, Or.inl ha⟩⟩

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests : CalculusRule := { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.conditions
      rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.body rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.result rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc, hT⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hT₁ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-1)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hT₂ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-2)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ hJ₂ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := power_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds hT.self_of_nhds dT hJ hJ₂
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  have ha : 0 < 1 + Real.artanh (1 / 2) := by have := linked_quadratic_weight_pos; linarith
  norm_num [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  exact ⟨Or.inl ha, ⟨Or.inl ha, Or.inl ha⟩⟩

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests : CalculusRule := { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy with
  id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.conditions
      rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.body rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.result rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, hArc, hT⟩ := hF
  obtain ⟨hEq, hmq, hm, hc⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hT₁ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-1)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hT₂ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x))) (p + (-2)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ hJ₂ => ⟨by tauto, ?_⟩⟩
  have dT := direct_inverse_weight_derivative ic he hd hArc.self_of_nhds (a := a) (b := b)
  have h := power_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds hT.self_of_nhds dT hJ hJ₂
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticDirectSample "x" (1 / 2)) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticDirectSample c) := by
  have ha : 0 < 1 + Real.artanh (1 / 2) := by have := linked_quadratic_weight_pos; linarith
  norm_num [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderTests, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, linkedQuadraticDirectSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one]
  exact ⟨Or.inl ha, ⟨Or.inl ha, Or.inl ha⟩⟩

/-- The linked orders are needed, but their sign is not. -/
def rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests : CalculusRule := { rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
  id := "integration.rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests"
  description := "Reduce linked monomial and quadratic orders without selection inequalities"
  conditions := linkedQuadraticOrderConditions }

private theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.conditions
      rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.body rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.result rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests, rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, linkedQuadraticOrderConditions, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression,
    Section07_03_04.hyperbolicArctangentExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨⟨hM, hQ⟩, ⟨hInv, hArc⟩, hT⟩ := hF
  obtain ⟨hEq, hmq, hm⟩ := hcs
  have he : e = -(c ^ 2 * d) := by linear_combination hEq
  have hd : d ≠ 0 := by
    intro h
    exact K.ne_zero _ _ hQ.self_of_nhds (by simp [he, h])
  have hn : c * t ≠ 0 := hInv.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hc := left_ne_zero_of_mul hn
  have hM₁ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hM₂ : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hM.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hQ₁ : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hQ.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hT₁ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hT₂ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .arctanh ((c * x)⁻¹)) (p + (-2)) :=
    hT.mono fun _ h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hc₂ := pow_ne_zero 2 hc
  have hm₂ := pow_ne_zero 2 hm
  refine ⟨by tauto, fun J hJ hJ₂ => ⟨by tauto, ?_⟩⟩
  have dT := reciprocal_inverse_weight_derivative ic he hd hn hArc.self_of_nhds (a := a) (b := b)
  have h := power_weight_recurrence K he hmq hc hd hm hM.self_of_nhds hQ.self_of_nhds hT.self_of_nhds dT hJ hJ₂
  convert h using 1; funext x; ring

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_holds_real : rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_holds_of_laws FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_holds_complex : rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex
    PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests_instance :
    (∀ c ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticReciprocalSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticReciprocalSample "x" 2) rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.body ∧
    (∀ i ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update linkedQuadraticReciprocalSample "x" 2) i.2) ∧
    ¬ (∀ c ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real linkedQuadraticReciprocalSample c) := by
  have ha : 0 < 1 + Real.artanh (1 / 2) := by have := linked_quadratic_weight_pos; linarith
  norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderTests, rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, linkedQuadraticReciprocalSample, linkedQuadraticOrderConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression,
    Section07_03_04.hyperbolicArctangentExpression]
  exact ⟨Or.inl ha, ⟨Or.inl ha, Or.inl ha⟩⟩

end OSR.Rubi
