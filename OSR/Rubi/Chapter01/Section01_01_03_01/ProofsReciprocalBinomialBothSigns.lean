module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.Toolkit.AbsoluteMonomial
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.QuotientWeight
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # A reciprocal-exponent binomial substitution on both sides of zero

Keep the signed substitution `y = x^n / (a + b x^n)`. The residual integrand
uses `y |y|^p`, not `y^(p+1)`, so it also has a value when `y < 0` and `p` is
not an integer. The matching factor outside the integral uses `|y|^p`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.FractionalPower.RealRule

/-- RUBI 4.17.3.0 1.1.3.1 #39, without parity or coefficient-sign alternatives. -/
def rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm : CalculusRule :=
  let r := rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate
  let x : Expr := .var "x"
  let y : Expr := .app2 .mul (.pow x (.var "n"))
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow x (.var "n")))) (.int (-1)))
  let powAbs (z : Expr) := .pow (.app1 .abs z) (.var "p")
  { r with
    id := "integration.rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm"
    conditions := r.conditions.take 3
    result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul x r.body) (powAbs y))
      (.pow (.var "n") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .mul (powAbs x) x)
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) x))) (.int (-1)))]
    description := "Rubi 4.17.3.0 1.1.3.1 #39, absolute value in the substituted power" }

private theorem binomial_absolute_weight_deriv {a b n p v : ℝ} (hv : v ≠ 0)
    (hY : v ^ n * (a + b * v ^ n)⁻¹ ≠ 0) (hQ : a + b * v ^ n ≠ 0) (hp : 1 + n * p = 0) :
    HasDerivAt (fun x : ℝ => x * (a + b * x ^ n) ^ p * |x ^ n * (a + b * x ^ n)⁻¹| ^ p * n⁻¹) 0 v := by
  have hD := hasStrictDerivAt_rpow_div_binomial (a := a) (b := b) (n := n) hv hQ
  have hA := ((hasStrictDerivAt_abs_pow (r := p) hY).comp v hD).hasDerivAt
  have hB := (hasDerivAt_rpow hQ p).comp v (((hasDerivAt_rpow hv n).const_mul b).const_add a)
  refine ((((hasDerivAt_id' v).mul hB).mul hA).mul_const n⁻¹).congr_deriv ?_
  simp only [Function.comp_def, Pi.mul_apply, id_eq, real_extension_pow_eq_rpow]
  generalize (a + b * v ^ n) ^ p = Qp, |v ^ n * (a + b * v ^ n)⁻¹| ^ p = Yp
  have hX : v ^ n ≠ 0 := left_ne_zero_of_mul hY
  have hn : n ≠ 0 := by intro h; simp [h] at hp
  field_simp
  linear_combination (a + b * v ^ n) * Qp * Yp * hp

set_option linter.unusedSimpArgs false in
theorem rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm_holds_real :
    rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm.HoldsForAllExponents .real :=
  substitutionHoldsForAllExponents_of_factor_derivative_zero (by decide) fun env hc => by
    have ha : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hn : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hp : (env "n")⁻¹ + env "p" = 0 := by
      have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
      simp only [ConditionHoldsWithPowers, evalWithPowers, real_extension_pow_eq_rpow, small_int_casts_real,
        Real.rpow_neg_one, one_mul] at h
      simpa using h.2.2
    have hnp : 1 + env "n" * env "p" = 0 := by field_simp at hp; linarith
    refine ⟨fun w => w * (env "a" + env "b" * w ^ env "n") ^ env "p" *
        |w ^ env "n" * (env "a" + env "b" * w ^ env "n")⁻¹| ^ env "p" * (env "n")⁻¹,
      fun w => w ^ env "n" * (env "a" + env "b" * w ^ env "n")⁻¹, fun v hF => ?_⟩
    dsimp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm,
      rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [definedWithPowers_real_var_iff, definedWithPowers_real_int_iff,
      definedWithPowers_real_binary_iff, definedWithPowers_real_inv_iff, definedWithPowers_real_unary_iff,
      definedWithPowers_real_pow_iff, definedWithPowers_abs_iff_real, real_interpretation_abs_eq, evalWithPowers, small_int_casts_real, real_extension_pow_eq_rpow,
      real_interpretation_function_values, Function.update_self, Function.update_of_ne, true_and, and_true,
      one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    obtain ⟨hV, hQp⟩ := hF
    have hv : v ≠ 0 := hV.elim (fun h => h.ne') And.left
    have hX : v ^ env "n" ≠ 0 := rpow_ne_zero (hV.symm.imp_left And.right) hv
    have hQ : env "a" + env "b" * v ^ env "n" ≠ 0 := hQp.elim (fun h => h.ne') And.left
    have hY := mul_ne_zero hX (inv_ne_zero hQ)
    have hpos := abs_pos.2 hY
    have hYp := (Real.rpow_pos_of_pos hpos (env "p")).ne'
    have hB : 1 + -1 * env "b" * (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) =
        env "a" * (env "a" + env "b" * v ^ env "n")⁻¹ := by field_simp; ring
    refine ⟨binomial_absolute_weight_deriv hv hY hQ hnp, ⟨hV, hV, hQ⟩, fun E hE hx => ?_,
      ⟨.inl hpos, mul_ne_zero (mul_ne_zero hYp hY) (hB.symm ▸ mul_ne_zero ha (inv_ne_zero hQ))⟩,
      _, hasStrictDerivAt_rpow_div_binomial hv hQ,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn hX) (inv_ne_zero hv)) ha)
        (inv_ne_zero (pow_ne_zero 2 hQ)), ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "n" (by decide) (by decide),
        hE "p" (by decide) (by decide)]
      exact ⟨⟨⟨⟨hV, hQp⟩, ⟨hV, hV, hQ⟩, .inl hpos⟩, hn⟩, rfl⟩
    · rw [hB]
      generalize |v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹| ^ env "p" = W at *
      generalize (env "a" + env "b" * v ^ env "n") ^ env "p" = A at *
      generalize env "a" + env "b" * v ^ env "n" = Q at *
      generalize v ^ env "n" = X at *
      field_simp

private noncomputable def reciprocalBinomialSample : String → ℝ
  | "a" => 3
  | "b" => 2
  | "n" => -3
  | "p" => 1 / 3
  | _ => -1

/-- At `x = -1`, the body is `1` and the signed substitution is `-1`. The absolute
value makes the residual integrand defined even though `p = 1/3`. -/
private theorem reciprocal_binomial_absolute_value_form_applies_real :
    let r := rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm
    let env := reciprocalBinomialSample
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ∀ i ∈ r.integrals, DefinedWithPowers I P env i.2 := by
  simp only [rubi01_01_03_01Rule039BinomialPowerSubstitutionAbsoluteValueForm,
    rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate, List.take, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [reciprocalBinomialSample, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, Real.rpow_intCast]
  exact ⟨-3, by norm_num⟩

end OSR.Rubi
