module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules072To097
public import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.conditions rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.body rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.result rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v" = v, env "n" = n at *
  obtain ⟨-, -, -, -, -, h3, h4⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  exact ⟨h3, ⟨⟨h1, h2⟩, h3, h4⟩, by field_simp⟩

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_real : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_off_all_cuts : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_of_laws InverseFunctionLawsNearPoint.complex

open OSR.Calculus in
/-- `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients.withConstantsOffCut with id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficientsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingAnyCoefficients_holds_off_all_cuts

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.conditions rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.body rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.result rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨Hr, H8⟩, hn4⟩, hp1.1, ⟨Hr, H8⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_real : rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.HoldsForAllExponents .real := rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_off_all_cuts : rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.conditions rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.body rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.result rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "F" = F, env "u0" = u0, env "u1" = u1,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, ⟨Hr, H8⟩, hn4⟩, ⟨hp1.1, H8⟩,
      ⟨Hr, H8⟩, hn6⟩, ⟨⟨Hr,
      (L.root_ne_zero Hr H1)⟩, Hr,
      (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_real : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.HoldsForAllExponents .real := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_off_all_cuts : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.conditions rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.body rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.result rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨Hr, H10⟩, hn4⟩, hp1.1, ⟨Hr, H10⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_real : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.HoldsForAllExponents .real := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_off_all_cuts : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
