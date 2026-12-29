module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Paired binomial recurrences at the constant coefficient -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
private theorem positive_paired_scale (c x n : ℂ) (hc : FieldInterpretation.complex.lt 0 c)
    (hx : x ∈ Complex.slitPlane) :
    c ∈ Complex.slitPlane ∧ c*x ∈ Complex.slitPlane ∧
      (c*x)^(2*n) = c^(2*n) * x^(2*n) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hx0 := Complex.slitPlane_ne_zero hx
  refine ⟨Complex.ofReal_mem_slitPlane.mpr hr, ?_, ?_⟩
  · simpa [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hr, hr.ne',
      mul_pos_iff_of_pos_left] using hx
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx0), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hx0, Complex.log_ofReal_mul hr hx0, Complex.ofReal_log hr.le,
      ← Complex.exp_add]
    ring_nf

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale : CalculusRule :=
  { rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale"
    legacyId := rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.legacyId
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .gt (.var "c") (.int 0), .nint (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale_holds_complex : rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  let L := InterpretationLaws.complex
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, hc, hn, hm⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hx := H9.resolve_right (fun h => hn h.2)
  obtain ⟨hcS, hcx, hs⟩ := positive_paired_scale c x n hc hx
  have hx0 := Complex.slitPlane_ne_zero hx
  have hc0 := Complex.slitPlane_ne_zero hcS
  have hcx0 := Complex.slitPlane_ne_zero hcx
  have hsquare : x ^ (2 * n) = (x ^ n) ^ (2 : ℕ) := by
    rw [two_mul, Complex.cpow_add _ _ hx0, pow_two]
  have hp5 := L.shift (v := x) (e := n + -1) (r := x ^ n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  have h1 := L.shift (v := c*x) (e := m+1) (r := (c*x)^m * (c*x)) 1 1 H8 rfl
    (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_one] <;> rfl)
  have h3 := L.shift (v := c*x) (e := m+1 + -1) (r := (c*x)^m) 1 0 H8 rfl
    (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_zero, pow_one, mul_one] <;> rfl)
  have hshift : (c*x)^(m+2*n) = (c*x)^m * (c^(2*n)*x^(2*n)) := by
    rw [show m+2*n = m+(2*n) by ring, Complex.cpow_add _ _ hcx0, hs]
  simp only [PowerExtension.complex] at h1 h3 hp5 ⊢
  simp only [h1.2, h3.2, hp5.2, hshift]
  have hp6 := L.shift (v := a1 + b1
      * (x ^ n)) (e := p + -1) (r := (a1 + b1 * x ^ n) ^ p * (a1 + b1
      * (x ^ n))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  have hp7 := L.shift (v := a2 + b2 * (x ^ n)) (e := p + -1) (r := (a2 + b2 * x ^ n) ^ p * (a2 + b2 * (x ^ n))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  have hp8 := L.shift (v := a1 + b1 * (x ^ n)) (e := p + -1
      * 1) (r := (a1 + b1 * x ^ n) ^ p * (a1 + b1
      * (x ^ n))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  have hp9 := L.shift (v := a2 + b2 * (x ^ n)) (e := p + -1
      * 1) (r := (a2 + b2 * x ^ n) ^ p * (a2 + b2
      * (x ^ n))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  simp only [PowerExtension.complex] at hp6 hp7 hp8 hp9
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero hc0 (hn1)
  have hn3 : c ^ (2*n) * (m + 1) ≠ 0 := by
    rw [show c ^ (2*n) * (m + 1) = c ^ (2*n) * (m + 1) by ring]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hc0)) (hn1)
  refine ⟨⟨⟨Or.inl hcx, H9, hp8.1⟩, H9, hp9.1⟩, ⟨⟨⟨⟨h1.1, H9, H10⟩, H9, H12⟩, hn2⟩, Or.inl hcS, hn3⟩, ?_⟩
  rw [hsquare]
  simp only [pow_two]
  have hY := L.pow_ne H9
  have hx1 : c ^ (2*n) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hc0)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a1 + b1 * (x ^ n) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : a2 + b2 * (x ^ n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize (x ^ n) = X1 at *
  generalize ((c*x)^m) = X2 at *
  generalize c ^ (2*n) = X3 at *
  generalize (a1 + b1*X1)^p = X5 at *
  generalize (a2 + b2*X1)^p = X6 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  linear_combination (X2 * X5 * X6 * X1 * p * n) * hq1


/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale : CalculusRule :=
  { rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale"
    legacyId := rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.legacyId
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .gt (.var "c") (.int 0), .nint (.var "n"),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale_holds_complex : rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  let L := InterpretationLaws.complex
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, hc, hn, H4, H5, H7, hp⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hx := H9.resolve_right (fun h => hn h.2)
  obtain ⟨hcS, hcx, hs⟩ := positive_paired_scale c x n hc hx
  have hx0 := Complex.slitPlane_ne_zero hx
  have hc0 := Complex.slitPlane_ne_zero hcS
  have hcx0 := Complex.slitPlane_ne_zero hcx
  have hsquare : x ^ (2 * n) = (x ^ n) ^ (2 : ℕ) := by
    rw [two_mul, Complex.cpow_add _ _ hx0, pow_two]
  have hp5 := L.shift (v := x) (e := n + -1) (r := x ^ n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_neg, zpow_ofNat, pow_one] <;> rfl)
  have hneg : (c*x)^(-1*2*n) = ((c^(2*n))⁻¹ * (x^(2*n))⁻¹) := by
    rw [show (-1 : ℂ)*2*n = -(2*n) by ring, Complex.cpow_neg, hs, mul_inv]
  have h1 : c^(2*n + -1*1) = c^(2*n) * c⁻¹ := by
    rw [mul_one, Complex.cpow_add _ _ hc0, Complex.cpow_neg_one]
  have h2 : (c*x)^(m + -1*2*n + 1) = (c*x)^m * ((c^(2*n))⁻¹ * (x^(2*n))⁻¹) * (c*x) := by
    rw [Complex.cpow_add _ _ hcx0, Complex.cpow_add _ _ hcx0, hneg, Complex.cpow_one]
  have h4 : (c*x)^(m + -1*2*n + 1 + -1) = (c*x)^m * ((c^(2*n))⁻¹ * (x^(2*n))⁻¹) := by
    rw [show m + -1*2*n + 1 + -1 = m + -1*2*n by ring, Complex.cpow_add _ _ hcx0, hneg]
  have h6 : (c*x)^(m + -1*2*n) = (c*x)^m * ((c^(2*n))⁻¹ * (x^(2*n))⁻¹) := by
    rw [Complex.cpow_add _ _ hcx0, hneg]
  simp only [PowerExtension.complex] at hp5 ⊢
  simp only [h1, h2, h4, hp5.2, h6]
  have hp7 := L.shift (v := a1 + b1
      * (x ^ n)) (e := p + 1) (r := (a1 + b1 * x ^ n) ^ p * (a1 + b1 * (x ^ n))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_one] <;> rfl)
  have hp8 := L.shift (v := a2 + b2 * (x ^ n)) (e := p + 1) (r := (a2 + b2 * x ^ n) ^ p * (a2 + b2 * (x ^ n))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_one] <;> rfl)
  have hp9 := L.shift (v := a1 + b1
      * (x ^ n)) (e := p + 1 + -1) (r := (a1 + b1 * x ^ n) ^ p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_zero, pow_one, mul_one] <;> rfl)
  have hp10 := L.shift (v := a2 + b2
      * (x ^ n)) (e := p + 1 + -1) (r := (a2 + b2 * x ^ n) ^ p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [PowerExtension.complex, zpow_ofNat, pow_zero, pow_one, mul_one] <;> rfl)
  simp only [PowerExtension.complex] at hp7 hp8 hp9 hp10
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : p + 1 ≠ 0 := hp
  have hn3 : 2*b1*b2*n*(p+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) H4) H7) H5) hp
  refine ⟨⟨⟨Or.inl hcx, H9, hp7.1⟩, H9, hp8.1⟩, ⟨⟨⟨⟨⟨Or.inl hcS, Or.inl hcx⟩, H9, hp7.1⟩, H9, hp8.1⟩, hn3⟩, Or.inl hcS,
      hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (((a1 + b1 * x ^ n) ^ p
      * (a2 + b2 * x ^ n) ^ p * (c*x)^m) / x ^ (2*n)) (by simpa [pow_two] using hsquare.symm) ?_
  have hx1 : c ^ (2*n) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hc0)
  have hx2 : x ^ (2*n) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hx0)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (x ^ n) = X1 at *
  generalize ((c*x)^m) = X2 at *
  generalize c ^ (2*n) = X3 at *
  generalize x ^ (2*n) = X4 at *
  generalize (a1 + b1*X1)^p = X5 at *
  generalize (a2 + b2*X1)^p = X6 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X5 * X6 * n * X1 * (p + 1)) * hq1


/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a1" then 2 else if s = "a2" then 2 else if s = "b2" then -1 else if s = "c" then 2 else if s = "n" then 1/3 else if s = "m" then -2 else 1
    (∀ c ∈ rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale.body := by
  norm_num [rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionOnPositiveScale, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  exact fun j hj => not_intCast_of_not_dvd (𝕜 := ℂ) 1 3 (by norm_num) (by decide) ⟨j,hj⟩

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a1" then 2 else if s = "a2" then 2 else if s = "b2" then -1 else if s = "c" then 2 else if s = "n" then 1/3 else if s = "m" then 2 else if s = "p" then -2 else 1
    (∀ c ∈ rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale.body := by
  norm_num [rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReductionOnPositiveScale, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  exact fun j hj => not_intCast_of_not_dvd (𝕜 := ℂ) 1 3 (by norm_num) (by decide) ⟨j,hj⟩

end OSR.Rubi
