module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules025To036OfXPowerTimesQuadraticBinomialTimesQuarticPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section

/-! # Quartic-power recurrences with a quadratic factor and exact divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- This recurrence needs only the two factors of its written divisor. -/
def rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy with
    id := "integration.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.conditions
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.body
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hn, hc⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by simp_all, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_trinomial a b c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors_holds_real : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real (fun _ => 1) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.conditions := by
  norm_num [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]

/-- This recurrence needs only the two factors of its written divisor. -/
def rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy with
    id := "integration.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:32"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.conditions
      rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.body
      rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.result rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hn, hc⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by simp_all, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_binomial a c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors_holds_real : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real (fun _ => 1) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy.conditions := by
  norm_num [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]

/-- The quartic binomial recurrence holds wherever its written divisors are nonzero. -/
def rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := "integration.rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:26"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.var "m")) (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0), .ne (.var "c") (.int 0)] }

variable [CharZero 𝕜] in
private theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.body
        rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.result
      rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors, rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hc⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by simp_all, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : 4 * p + m + 1 = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithWrittenDivisors, rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

/-- The recurrence raising the quartic order needs only its written divisor. -/
def rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:33"
    conditions := [.ne (.var "a") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨ha, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by simp_all, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_trinomial a b c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real (fun _ => 1) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real (fun _ => 1) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]

end OSR.Rubi
