module

public import OSR.Rubi.Chapter08.Section08_09.ProofsProductLogErrorFunctionsWithRootDomains
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_09.LemmasProductLogPositivityAndOpenMap
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # ProductLog and error-function primitives of a monomial with principal constant roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

private theorem principal_pi_root (E : HeadInterpretation ℂ) (u : ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2 :=
  Complex.mul_cpow (by
    change (Real.pi : ℂ).arg + u.arg ∈ _
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, zero_add]
    exact Complex.arg_mem_Ioc u) _

private theorem principal_root_sq (E : HeadInterpretation ℂ) (u : ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).root u 2 ^ 2 = u := by
  change ComplexFunctions.sqrt u ^ 2 = u
  simp [ComplexFunctions.sqrt]

theorem rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_complex :
    rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.HoldsForAllExponentsWithHeads rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => ⟨by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let C := TrigAndExpLaws.complexWithHeads E
  let R := InverseAndHalfIntegerPowerLaws.complex E
  let Q := SquareRootLaws.complex E
  let S := SignSymmetryLaws.complex E
  let W := Heads.complexProductLog
  let D := Heads.productLogPlane
  have hEi := ErfiHeadHasItsMeaning.complex (by simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
    [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    hEi.head, hEi.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : ℂ) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * n := ⟨_, rfl⟩
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact ‹¬I.root (c * n) 2 = 0›
  have hn0 : n ≠ 0 := by
    intro h
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((principal_root_sq E κ).trans (by rw [hκe, h]; simp)))
  have hnk : n * k = -1 := by
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : I.pi * c * n = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hq2 : I.root (I.pi * κ) 2 = I.root I.pi 2 * I.root κ 2 := principal_pi_root E κ
  have hq5 : I.root κ 2 ^ 2 = κ := principal_root_sq E κ
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : ℂ) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : ℂ) := K.int_defined _ _ hc
  dsimp only [I, P, W] at hκp hq2 hT hW hx
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      rw [mul_inv, hk]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

theorem rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_complex :
    rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.HoldsForAllExponentsWithHeads rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => ⟨by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let C := TrigAndExpLaws.complexWithHeads E
  let R := InverseAndHalfIntegerPowerLaws.complex E
  let Q := SquareRootLaws.complex E
  let S := SignSymmetryLaws.complex E
  let W := Heads.complexProductLog
  let D := Heads.productLogPlane
  have hEf := ErfHeadHasItsMeaning.complex (by simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
    [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    hEf.head, hEf.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : ℂ) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * n) := ⟨_, rfl⟩
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact ‹¬I.root (-(c * n)) 2 = 0›
  have hn0 : n ≠ 0 := by
    intro h
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((principal_root_sq E κ).trans (by rw [hκe, h]; simp)))
  have hnk : n * k = -1 := by
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : -(I.pi * c * n) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hq2 : I.root (I.pi * κ) 2 = I.root I.pi 2 * I.root κ 2 := principal_pi_root E κ
  have hq5 : I.root κ 2 ^ 2 = κ := principal_root_sq E κ
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEf.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : ℂ) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : ℂ) := K.int_defined _ _ hc
  dsimp only [I, P, W] at hκp hq2 hT hW hx
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      rw [inv_neg, mul_inv, hk]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

theorem rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_complex :
    rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.HoldsForAllExponentsWithHeads rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erf, Heads.productLog],
    fun E hE => ⟨by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let C := TrigAndExpLaws.complexWithHeads E
  let R := InverseAndHalfIntegerPowerLaws.complex E
  let Q := SquareRootLaws.complex E
  let S := SignSymmetryLaws.complex E
  let W := Heads.complexProductLog
  let D := Heads.productLogPlane
  have hEf := ErfHeadHasItsMeaning.complex (by simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
    [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    hEf.head, hEf.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * (k : ℂ)⁻¹ := ⟨_, rfl⟩
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact hk ▸ ‹¬I.root (c * (p + -2⁻¹)⁻¹) 2 = 0›
  have hk0 : (k : ℂ) ≠ 0 := fun h => by
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((principal_root_sq E κ).trans (by rw [hκe, h]; simp)))
  have hκp : I.pi * c * (k : ℂ)⁻¹ = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hq2 : I.root (I.pi * κ) 2 = I.root I.pi 2 * I.root κ 2 := principal_pi_root E κ
  have hq5 : I.root κ 2 ^ 2 = κ := principal_root_sq E κ
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hT0).2
    exact hm.symm
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEf.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : ℂ) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : ℂ) := K.int_defined _ _ hc
  dsimp only [I, P, W] at hκp hq2 hT hW hx hm'
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

theorem rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions_holds_complex :
    rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.HoldsForAllExponentsWithHeads rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.erfi, Heads.productLog],
    fun E hE => ⟨by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let C := TrigAndExpLaws.complexWithHeads E
  let R := InverseAndHalfIntegerPowerLaws.complex E
  let Q := SquareRootLaws.complex E
  let S := SignSymmetryLaws.complex E
  let W := Heads.complexProductLog
  let D := Heads.productLogPlane
  have hEi := ErfiHeadHasItsMeaning.complex (by simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]) hE
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp
    [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions.heads, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  intro env hcs t hF
  simp [rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedFormWithRootConditions, rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    hEi.head, hEi.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have hcW0 := K.ne_zero _ _ hcW.self_of_nhds
  have hc : c ≠ 0 := left_ne_zero_of_mul hcW0
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds (right_ne_zero_of_mul hcW0))
  have hd : d ≠ 0 := by
    intro hd
    have hden : ∀ᶠ x in 𝓝 t, d + d * W (a * P.pow x n) ≠ 0 ∨
        P.powDefined (d + d * W (a * P.pow x n)) (-1) := ‹_›
    exact (hden.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [hd])
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * (k : ℂ)⁻¹) := ⟨_, rfl⟩
  have hq4 : I.root κ 2 ≠ 0 := by rw [hκe]; exact hk ▸ ‹¬I.root (-(c * (p + -2⁻¹)⁻¹)) 2 = 0›
  have hk0 : (k : ℂ) ≠ 0 := fun h => by
    exact hq4 (pow_eq_zero_iff two_ne_zero |>.1 ((principal_root_sq E κ).trans (by rw [hκe, h]; simp)))
  have hκp : -(I.pi * c * (k : ℂ)⁻¹) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hq2 : I.root (I.pi * κ) 2 = I.root I.pi 2 * I.root κ 2 := principal_pi_root E κ
  have hq5 : I.root κ 2 ^ 2 = κ := principal_root_sq E κ
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hT0).2
    exact hm.symm
  have hR := Section08_09.hasDerivAt_sqrt_mul_productLog_pow wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := Section08_09.productLog_zpow_eq_zpow_mul_inv_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : ℂ) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : ℂ) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : ℂ) := K.int_defined _ _ hc
  dsimp only [I, P, W] at hκp hq2 hT hW hx hm'
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

end OSR.Rubi
