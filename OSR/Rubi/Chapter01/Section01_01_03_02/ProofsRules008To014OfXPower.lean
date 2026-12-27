module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.2 #12: rewriting as the same integral. -/
theorem rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.conditions
      rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.body rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.result
      rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated_holds_real : rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated_holds_complex : rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1132r13` with the condition `a ≠ 0`. -/
def rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction with
    id := rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #13: rewriting as another integral. -/
theorem rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.conditions
      rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.body
        rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.result
      rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate, rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hn2 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd3.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz3 : a + b * W6 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_real : rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

theorem rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.x rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution .real :=
  rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (K.int_div_condition_of_int_div_two_mul hn (hc _
    (List.mem_of_getElem? (i := 1) rfl))) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, k1, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 := by linear_combination (norm := (field_simp; ring)) (2 * n) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H10)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1 + -1) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 2
      * n) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1)
      * P.pow x n ^ 2) 1 2 0 H11 H12
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H3)
      (by linear_combination ((-1) * 2 * n) * h)
  have hn2 : -(a2 * b1) / b2 * a2 * ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1) = (2
        * b1 * n * a2 ^ 2 * (p - (k1 : 𝕜) + 1)) / (b2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))
        (pow_ne_zero _ H9)) (hn1)) (H10)
  refine ⟨⟨⟨hp4.1, H12, H13⟩, H12, H15⟩, ⟨⟨⟨⟨hp1.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 ≠ 0 := by
    rw [show (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 = (-2) * n
        * (p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction_holds_real : rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction_holds_complex : rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction_holds_complex : rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction, rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction_holds_real : rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction, rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
