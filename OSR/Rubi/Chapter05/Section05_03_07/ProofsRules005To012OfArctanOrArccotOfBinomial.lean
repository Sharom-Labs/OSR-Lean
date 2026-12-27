module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootOverLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalAffine

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR

theorem Section05_03_07.hasDerivAt_arctan_sqrt_quadratic_div_linear (a b c t:ℝ) (hb : b + c^2 = 0) (hp : 0<a+b*t^2) (ct : c*t ≠ 0) :
    HasDerivAt (fun w => Real.arctan (Toolkit.sqrtOverCTimesXValue a b c w)) (-c / Toolkit.sqrtOfAPlusBTimesSquareValue a b t) t := by
  have h := (Real.hasDerivAt_arctan' _).comp t (Toolkit.hasDerivAt_sqrtOverCTimesXValue a b c t hp ct)
  apply h.congr_deriv
  let R := Toolkit.sqrtOfAPlusBTimesSquareValue a b t
  have nz : R ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change (1+(R/(c*t))^2)⁻¹*((b*t/R*(c*t)-R*c)/(c*t)^2) = -c/R
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp ct
  have unit : 1+(R/(c*t))^2 ≠ 0 := by positivity
  rw [inv_mul_eq_iff_eq_mul₀ unit,show b = -(c^2) by linarith]
  field_simp [cn,tn,nz]
  all_goals ring

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_real_integer_exponents : rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.Holds .real := Toolkit.mul_power_reciprocal_affine_holds _ .arctan _

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_complex_integer_exponents : rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.Holds .complex := Toolkit.mul_power_reciprocal_affine_holds _ .arctan _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #12: rewriting as another integral. -/
theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.conditions
      rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.body rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.result
      rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.integrals := by
  intro env _ t hF
  simp [rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : (c * (a + b * P.pow x (n))⁻¹)⁻¹ = (a * (c)⁻¹ + b * P.pow x (n) * (c)⁻¹) := by
    rw [mul_inv, inv_inv]; ring
  simp only [hr1] at hF ⊢
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2 = 0 ∨ P.powDefined
    (1 + (a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_real : rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.HoldsForAllExponents .real :=
  rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #5: rewriting as another integral. -/
theorem rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.conditions
      rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.body rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.result
      rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, -, -⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n) ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (atc.arctan _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (a + b * W5) ^ 2 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

/-- 5.3.7 #6: rewriting as another integral. -/
theorem rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.conditions
      rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.body rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.result
      rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, -, -⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi] with x hba hbb hbc hbd hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (a + b * W5)⁻¹ ^ 2 = (1 + (a + b * W5) ^ 2) * ((a + b * W5) ^ 2)⁻¹ := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (a + b * W5) ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (a + b * W5) ^ 2 = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.conditions rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.body rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.result rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_real : rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.HoldsForAllExponents .real := rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_off_all_cuts : rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.HoldsOffAllCuts .complex := rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_complex : rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi
