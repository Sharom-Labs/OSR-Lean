module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule045AndUnreleasedRule129
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.conditions rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.body rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.result rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ Hr]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp5 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨hp1.1, Hr, hp4.1⟩, Hr, hp5.1⟩, ⟨hp3.1,
      (zpow_ne_zero k1 H4)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hz3 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * c) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * c ^ k1 := by
    rw [show 4 * c = (2 : 𝕜) ^ (2 : ℤ) * c by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz3]
  have hz2 : (a + b * x + c * x ^ 2) ^ k1 = (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ^ k1 * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1 * 1
      * (((2 : 𝕜) ^ k1) ^ 2 * c ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn6, hb1, one_zpow]
  rw [hz2]
  ring

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.conditions rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.body rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.result rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H2 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, Hr,
      (L.root_ne_zero Hr H2)⟩, Hr, Hr,
      (L.root_ne_zero Hr H2)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H2)
  have hs1 := L.root_sq _ Hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_real : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
