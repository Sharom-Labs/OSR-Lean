module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules018To019OfQuadraticPowerByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BalancedLogarithmPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Splitting a quadratic weight independently of the logarithm order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

private theorem split_quadratic_weight (L : InterpretationLaws I P) {b d f g h a c x m : K}
    {k : ℤ} (hm : m = k) (hf : b*d*f + -1*a*c*h = 0)
    (hg : b*d*g + -1*h*(b*c+a*d) = 0)
    (hb : P.powDefined b m) (hd : P.powDefined d m)
    (hQ : P.powDefined (f+g*x+h*x^2) m) :
    P.powDefined h m ∧ P.powDefined (a+b*x) m ∧ P.powDefined (c+d*x) m ∧
      P.pow (f+g*x+h*x^2) m =
        P.pow h m * (P.pow b m * P.pow d m)⁻¹ * (P.pow (a+b*x) m * P.pow (c+d*x) m) := by
  subst m
  have hfac : b*d*(f+g*x+h*x^2) = h*(a+b*x)*(c+d*x) := by
    linear_combination hf + x*hg
  have hnz : b*d*(f+g*x+h*x^2) ≠ 0 := mul_ne_zero (mul_ne_zero ((L.pow_int_defined_iff_ne_zero k).1 hb) ((L.pow_int_defined_iff_ne_zero k).1 hd)) ((L.pow_int_defined_iff_ne_zero k).1 hQ)
  rw [hfac] at hnz
  simp only [mul_ne_zero_iff] at hnz
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int]
  refine ⟨hnz.1.1, hnz.1.2, hnz.2, ?_⟩
  have hp := congrArg (fun u : K => u^k) hfac
  simp only [mul_zpow] at hp
  have H : b^k * d^k ≠ 0 := by simpa only [L.pow_int] using mul_ne_zero (L.pow_ne hb) (L.pow_ne hd)
  calc
    _ = (b^k * d^k)⁻¹ * ((b^k * d^k) * (f+g*x+h*x^2)^k) := by rw [← mul_assoc, inv_mul_cancel₀ H, one_mul]
    _ = _ := by rw [hp]; ring

end

def rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder : CalculusRule :=
  { rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate with
    id := "integration.rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
      .int (.var "m"),
      .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)] }

private theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.conditions rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.body rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.result rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hf, hg, ⟨k, hk⟩, hb0, hd0⟩ := hc
  obtain ⟨hQ, hlog⟩ := hF
  have hb : P.powDefined (env "b") (env "m") := hk.symm ▸ L.pow.int_defined _ k hb0
  have hd : P.powDefined (env "d") (env "m") := hk.symm ▸ L.pow.int_defined _ k hd0
  have hbd := mul_ne_zero (L.pow_ne hb) (L.pow_ne hd)
  obtain ⟨hh, hu, hv, he⟩ := split_quadratic_weight L hk hf hg hb hd hQ
  simp only [assignmentWithIntegrals, exprValue, ite_false, String.reduceEq, ite_true,
    Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg,
    zpow_neg, zpow_one] at ⊢
  refine ⟨⟨⟨hu, hv⟩, hlog⟩, ⟨hh, ⟨hb, hd⟩, hbd⟩, ?_⟩
  rw [he]; simp only [mul_assoc]

def rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder : CalculusRule :=
  { rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate with
    id := "integration.rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:17"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
      .int (.var "m"),
      .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)] }

private theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.conditions rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.body rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.result rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hn, hf, hg, ⟨k, hk⟩, hb0, hd0⟩ := hc
  obtain ⟨hQ, ⟨⟨hU, hV⟩, hlog⟩, hW⟩ := hF
  have hb : P.powDefined (env "b") (env "m") := hk.symm ▸ L.pow.int_defined _ k hb0
  have hd : P.powDefined (env "d") (env "m") := hk.symm ▸ L.pow.int_defined _ k hd0
  have hbd := mul_ne_zero (L.pow_ne hb) (L.pow_ne hd)
  obtain ⟨hh, hu, hv, he⟩ := split_quadratic_weight L hk hf hg hb hd hQ
  obtain ⟨hN, hi, heN⟩ := balanced_log_reciprocal L negPow hn hV
  simp only [assignmentWithIntegrals, exprValue, ite_false, String.reduceEq, ite_true,
    Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg,
    zpow_neg, zpow_one] at ⊢
  rw [heN] at hlog hW ⊢
  refine ⟨⟨⟨hu, hv⟩, ⟨⟨hU, hN, hi⟩, hlog⟩, hW⟩, ⟨hh, ⟨hb, hd⟩, hbd⟩, ?_⟩
  rw [he]; simp only [mul_assoc]

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_holds_real : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.HoldsForAllExponents .real :=
  rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_holds_complex : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_holds_real : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.HoldsForAllExponents .real :=
  rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_of_laws InterpretationLaws.real balanced_log_real_reciprocal

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_holds_complex : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_of_laws InterpretationLaws.complex balanced_log_complex_reciprocal

/-- Near zero the quadratic is `(1+x)^2`; the two log orders are `1/2` and `-1/2`. -/
def splitQuadraticSample {K : Type} [Field K] (s : String) : K :=
  if s = "n" then 1/2 else if s = "mn" ∨ s = "p" then -(1/2) else
  if s = "g" then 2 else if s = "B" then 0 else 1

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_instance_real :
    (∀ c ∈ rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real splitQuadraticSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update splitQuadraticSample "x" x) rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.body := by
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x := by
    have hc : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
    exact hc.eventually (by simpa only [add_zero] using (lt_mem_nhds (by norm_num) : ∀ᶠ y : ℝ in 𝓝 1, 0 < y))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder, splitQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.one_rpow]
  · filter_upwards [hnear] with x hx
    have hx0 : 1 + x ≠ 0 := hx.ne'
    have hfac : 1 + 2 * x + x ^ 2 = (1 + x)^2 := by ring
    norm_num [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, splitQuadraticSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Real.one_rpow, hx, hx0, hfac, Real.rpow_neg_one, mul_inv_cancel₀ hx0, inv_pos.mpr hx]


theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder_instance_complex :
    (∀ c ∈ rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex splitQuadraticSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.varyingVariables
      (Function.update splitQuadraticSample "x" x) rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder.body := by
  have hnear : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
    exact hc (by simpa only [add_zero] using (Complex.isOpen_slitPlane.mem_nhds (by simp) : ∀ᶠ y : ℂ in 𝓝 1, y ∈ Complex.slitPlane))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder, splitQuadraticSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_cpow, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]
  · filter_upwards [hnear] with x hx
    have hx0 : 1 + x ≠ 0 := Complex.slitPlane_ne_zero hx
    have hfac : 1 + 2 * x + x ^ 2 = (1 + x)^2 := by ring
    norm_num [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate, splitQuadraticSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      Complex.one_cpow, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hx, hx0, hfac, Complex.cpow_neg_one, mul_inv_cancel₀ hx0]
    exact Or.inr ⟨1, Int.cast_one.symm⟩

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_instance_real :
    (∀ c ∈ rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real splitQuadraticSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update splitQuadraticSample "x" x) rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.body := by
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x := by
    have hc : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
    exact hc.eventually (by simpa only [add_zero] using (lt_mem_nhds (by norm_num) : ∀ᶠ y : ℝ in 𝓝 1, 0 < y))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder, splitQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.one_rpow]
  · filter_upwards [hnear] with x hx
    have hx0 : 1 + x ≠ 0 := hx.ne'
    have hfac : 1 + 2 * x + x ^ 2 = (1 + x)^2 := by ring
    norm_num [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, splitQuadraticSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Real.one_rpow, hx, hx0, hfac, zpow_neg, zpow_one, mul_inv_cancel₀ hx0]

    exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder_instance_complex :
    (∀ c ∈ rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex splitQuadraticSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.varyingVariables
      (Function.update splitQuadraticSample "x" x) rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder.body := by
  have hnear : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
    exact hc (by simpa only [add_zero] using (Complex.isOpen_slitPlane.mem_nhds (by simp) : ∀ᶠ y : ℂ in 𝓝 1, y ∈ Complex.slitPlane))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder, splitQuadraticSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_cpow, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList]
  · filter_upwards [hnear] with x hx
    have hx0 : 1 + x ≠ 0 := Complex.slitPlane_ne_zero hx
    have hfac : 1 + 2 * x + x ^ 2 = (1 + x)^2 := by ring
    norm_num [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingWithIntegralQuadraticOrder, rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewritingNondegenerate, splitQuadraticSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      Complex.one_cpow, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hx, hx0, hfac, zpow_neg, zpow_one, mul_inv_cancel₀ hx0]

    exact Or.inr ⟨1, Int.cast_one.symm⟩

end OSR.Rubi
