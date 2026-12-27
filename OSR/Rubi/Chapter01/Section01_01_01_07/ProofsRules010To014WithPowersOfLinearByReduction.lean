module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.7 #19 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction] at hΦ

/-- 1.1.1.7 #18 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction] at hΦ

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "C" = C, env "c" = c,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, ⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) = d * f * h₀ * ((k1 : 𝕜) + 3) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  have hn3 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H7 hn3
  have hn5 : c + d * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H8 hn6
  have hn8 : e + f * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn10 := L.ne_zero_of_root_ne_zero H9 hn9
  have hn11 : g + h₀ * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, hn2⟩, hn2⟩, ⟨fun _ => hn5,
      fun _ => hn8⟩, fun _ => hn11⟩, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn12 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  have hs3 := L.root_sq _ H9
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.body rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.result rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H6
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H9 hn6)))
        ((L.root_ne_zero H10 hn9))) (hn2)
  have hn11 : b * f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show b * f * h₀ * I.root (c + d * x) 2 = b * f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H5)) (H6)) ((L.root_ne_zero H8 hn3))
  have hn12 : I.root (a + b
      * x) 2 ≠ 0 := fun h => H11
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn13 := L.ne_zero_of_root_ne_zero H7 hn12
  have hn14 : a + b * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨⟨Or.inr hp1.1, H9⟩, H10⟩, hn10⟩, ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩, H10⟩,
      H8, hn11⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5))
          (H6)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5))
          (H6)⟩, ⟨⟨fun _ => hn14, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H9 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H10 hn9)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  have hs4 := L.root_sq _ H10
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.body rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.result rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6)))
        ((L.root_ne_zero H9 hn9))) (hn2)
  have hn11 : b * f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show b * f * h₀ * I.root (c + d * x) 2 = b * f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H4)) (H5)) ((L.root_ne_zero H7 hn3))
  have hn12 : I.root (a + b
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn13 := L.ne_zero_of_root_ne_zero H6 hn12
  have hn14 : a + b * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨⟨Or.inr hp1.1, H8⟩, H9⟩, hn10⟩, ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩, ⟨⟨⟨⟨⟨⟨H6, H8⟩, H9⟩,
      H7, hn11⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H4))
          (H5)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H4))
          (H5)⟩, ⟨⟨fun _ => hn14, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H9 hn9)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H6
  have hs3 := L.root_sq _ H8
  have hs4 := L.root_sq _ H9
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
