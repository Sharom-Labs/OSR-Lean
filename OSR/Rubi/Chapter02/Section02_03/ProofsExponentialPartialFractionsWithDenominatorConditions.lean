module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules072To097

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: partial fractions with the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split the quadratic denominator without tests on the numerator or exponent. -/
def rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions : CalculusRule := { rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients with
  id := "integration.rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
      (.int 2)) (.int 0)] }

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.conditions rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.body rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.result rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions, rubi02_03Rule072LinearPowerOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "c" = c at *
  obtain ⟨hc, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H10 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (hn1)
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
  refine ⟨⟨⟨H7, ⟨Hr, H8⟩, hn4⟩, H7, ⟨Hr, H8⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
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

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_real : rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts : rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi02_03Rule072LinearPowerOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts

/-- Split the quadratic denominator without tests on the numerator or exponent. -/
def rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions : CalculusRule := { rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients with
  id := "integration.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
      (.int 2)) (.int 0)] }

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.conditions rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.body rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.result rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions, rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "F" = F, env "u0" = u0, env "u1" = u1,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H11 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (hn1)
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
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨Hr, H8⟩, hn4⟩, ⟨H7, H8⟩,
      ⟨Hr, H8⟩, hn6⟩, ⟨⟨Hr,
      (L.root_ne_zero Hr H1)⟩, Hr,
      (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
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

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_real : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts

/-- Split the quadratic denominator without tests on the numerator or exponent. -/
def rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions : CalculusRule := { rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients with
  id := "integration.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
      (.int 2)) (.int 0)] }

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.conditions rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.body rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.result rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions, rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H13 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (hn1)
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
  refine ⟨⟨⟨H9, ⟨Hr, H10⟩, hn4⟩, H9, ⟨Hr, H10⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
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

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_real : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionWithDenominatorConditions_holds_off_all_cuts

end OSR.Rubi
