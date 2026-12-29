module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Functions
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Integration by parts at arbitrary monomial orders

The source already contains both monomial powers, so their difference
and its unit shift are defined on the source domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem subtract_power_order {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (A : PowerAlgebraLaws I P) {x m n : 𝕜} (hm : P.powDefined x m) (hn : P.powDefined x n) :
    P.powDefined x (m + -n) ∧ P.pow x (m + -n) = P.pow x m * (P.pow x n)⁻¹ := by
  have h := A.mul_int x n (-1) hn
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg, zpow_one] at h
  obtain ⟨hd, he⟩ := A.add x m (-n) hm h.1
  exact ⟨hd, he.trans (congrArg (P.pow x m * ·) h.2)⟩

/-- Keep only the written coefficient divisor and the first power of tangent or cotangent. -/
def rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder : CalculusRule := { rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy with
  id := "integration.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19"
  conditions := [.eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)] }

private theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (_cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.conditions
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.body
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.result rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, ⟨hb, hn⟩, hp⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x n := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x n) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x n)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n) :=
    (hb1.and hb2).mono fun _ h => (subtract_power_order A h.1 h.2).1
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t n) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 a b (P.pow t n) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .sec (a + b * P.pow v n)) hb4.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ ht, (subtract_power_order A hb1.self_of_nhds hb2.self_of_nhds).2]
  generalize P.pow (I.fn .sec (a + b * P.pow t n)) p = W
  have h3 := A.ne_zero _ _ hb2.self_of_nhds
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, zpow_neg] at *
  generalize P.pow t n = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_real : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.HoldsForAllExponents .real :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_off_all_cuts : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.HoldsOffAllCuts .complex :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_complex : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyAtAnyMonomialOrder_holds_off_all_cuts


/-- Keep only the written coefficient divisor and the first power of tangent or cotangent. -/
def rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder : CalculusRule := { rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction with
  id := "integration.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20"
  conditions := [.eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)] }

private theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.conditions
      rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.body
      rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.result rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder, rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, ⟨hb, hn⟩, hp⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x n := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x n) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x n)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n) :=
    (hb1.and hb2).mono fun _ h => (subtract_power_order A h.1 h.2).1
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t n) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 a b (P.pow t n) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .csc (a + b * P.pow v n)) hb4.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ ht, (subtract_power_order A hb1.self_of_nhds hb2.self_of_nhds).2]
  generalize P.pow (I.fn .csc (a + b * P.pow t n)) p = W
  have h3 := A.ne_zero _ _ hb2.self_of_nhds
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize P.pow t n = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_real : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.HoldsForAllExponents .real :=
  rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_off_all_cuts : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.HoldsOffAllCuts .complex :=
  rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_complex : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionAtAnyMonomialOrder_holds_off_all_cuts


end OSR.Rubi
