module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1127r21` with the conditions `b ≠ 0`, `c ≠ 0` and `n + p + 1 ≠ 0`. -/
def rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .or (.gt (.int (-1)) (.var "n")) (.gt (.app2 .add (.var "n") (.var "p")) (.int 0))] ++ [.ne (.var "b") (.int 0), .ne
      (.var "c") (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)]
      }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.7 #21: raising `n` by 1. -/
theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.conditions rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.body rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.result rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 H6
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 2) (r := c ^ k1 * (c ^ 2)⁻¹) (k1 - 2) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1 * (c + d
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H7 ⊢
  have hn3 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn4 : c + -1 * d * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : b * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = b * I.root (-(b
        * c ^ 2) / d ^ 2 + b * x ^ 2) 2 by (field_simp)]
    exact mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨⟨hp3.1, hp5.1⟩, hp6.1⟩, hn4⟩, ⟨⟨⟨⟨hp3.1,
      hp4.1⟩, hr1, hn5⟩, H4⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize (c + d * x) ^ k1 = X1 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X2 at *
  generalize (2 : 𝕜) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : c + -1 * d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule012LinearPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
