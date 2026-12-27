module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #150: splitting into two integrals. -/
theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.conditions
      rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.body
        rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.result
      rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn2 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2) 2 = 0 ∨ P.powDefined (I.root (a + b * x ^ 2) 2)
    (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize I.root (a + b * t ^ 2) 2 = z1 at *
  generalize I.root (c + d * t) 2 = z2 at *
  field_simp
  grind

theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r155` with the condition `d ≠ 0`. -/
def rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #155: splitting into two integrals. -/
theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.conditions
      rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.body
        rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.result
      rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2, ho3, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho23n := oc.ne _ _ (oc.trans _ _ _ ho2 ho3)
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + (-1)) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_real : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1) (r := P.pow (c + d * x) n
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) 1 (k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H3)
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz3 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz3
  have hp6 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1 + -1) (r := P.pow (c + d
      * x) n * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) 1 (k1 - 2) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  have hp9 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 2) (r := (c + d * x) ^ k1
      * ((c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H9, H10⟩, ⟨⟨hp5.1, hp1.1⟩, hp8.1⟩, hp9.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (inv_ne_zero (H3)))) (H1)⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H6) ((zpow_ne_zero k1 H3))) (H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x ^ 2) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize x ^ k1 = X3 at *
  generalize (c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + n + 2 * ((k2 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
