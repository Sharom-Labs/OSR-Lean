module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules077To087OfOneOverProductOfQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_03.Lemmas
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #r1223c79: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions
    rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result
      rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => quartic_factors_pos_and_sqrt_mul_eq hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c80: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions
    rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result
      rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Section01_02_02_03.sqrt_factors_mul_eq_sqrt_quartic_binomial hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H10, H11⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 = (a + b * x ^ 2 + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (a + b
      * x ^ 2 + c * x ^ 4) ^ k1) k1 H10
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hz1 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2)) (k1 + 1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H9 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c
      * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩,
      H11⟩, ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H9)
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H8 (by push_cast; ring)
  have hb1 : (a + c * x ^ 4) ^ k1 = (a + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * (a + c * x ^ 4) ^ k1) k1 H8
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hz1 : (a * e ^ 2 + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c * d ^ 2)) (k1 + 1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : (a + c * x ^ 4) ^ (k1 + 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1 * (a + c * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))) (H9)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩, H9⟩,
      ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩,
      hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

end OSR.Rubi
