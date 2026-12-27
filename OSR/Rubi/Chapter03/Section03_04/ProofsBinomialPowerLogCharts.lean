module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_04.ProofsWithoutSelectionConditions
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.BinomialPowerLogCut
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant

@[expose] public noncomputable section

/-! # Integration by parts with a logarithm of a binomial power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi03_04Rule002LogOfBinomialPowerReduction with
    id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [] }

def rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule002LogOfBinomialPowerReduction.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.conditions rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.body rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.result rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H8)
  field_simp
  subst eD1
  ring

theorem rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule002LogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart : CalculusRule := { rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors with
    id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule002LogOfBinomialPowerReduction.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReduction.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart]) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart])
    simpa [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc]
      using h
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule002LogOfBinomialPowerReductionWithWrittenDivisors])

open OSR.Calculus in
/-- `rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReduction.heads]) rubi03_04Rule002LogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule := { rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy with
    id := "integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.body
        rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p *
      (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := hc
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)) hn1
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  have hf0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule := { rubi03_04Rule002LogOfBinomialPowerReductionListCopy with
    id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [] }

def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.conditions rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.body
        rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.result rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p *
      (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, and_true]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H8)
  field_simp
  subst eD1
  ring

theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart : CalculusRule := { rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors with
    id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart]) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart])
    simpa [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule002LogOfBinomialPowerReductionListCopy, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc]
      using h
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithWrittenDivisors])

open OSR.Calculus in
/-- `rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads

theorem rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule002LogOfBinomialPowerReductionListCopy.heads]) rubi03_04Rule002LogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart : CalculusRule := { rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions with
    id := "integration.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart"
    description := "Integration by parts with a binomial logarithm on its slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads

theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart]) (by simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart])
    simp only [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Function.update_of_ne (by decide : "p" ≠ "x"), FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, true_and, and_true, false_or] at h ⊢
    tauto
  · intro E _
    exact sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads

theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads]) rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart : CalculusRule := { rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart"
    description := "Integration by parts with a binomial logarithm on its slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart]) (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart])
    simp only [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Function.update_of_ne (by decide : "p" ≠ "x"), FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, true_and, and_true, false_or] at h ⊢
    tauto
  · intro E _
    exact sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads

theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads]) rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_holds_off_all_cuts

def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart : CalculusRule := { rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
    id := "integration.rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart"
    description := "Integration by parts with a binomial logarithm on its slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads : List HeadSemantics := rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads

theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart]) (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart])
    simp only [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, DefinedWithPowers, evalWithPowers, Function.update_self,
      Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
      Function.update_of_ne (by decide : "p" ≠ "x"), FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, true_and, and_true, false_or] at h ⊢
    tauto
  · intro E _
    exact sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions])

open OSR.Calculus in
/-- `rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads

theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads]) rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction with
    id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [] }

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.body rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  let A := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)
  have hs := L.shift (v := A) (e := q + -1) (r := P.pow A q * A⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, A])
  dsimp [A] at hs
  simp only [mul_one, hs.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hs.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) q = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H9)
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart : CalculusRule := { rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors with
    id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart]) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart])
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc] at h ⊢
    tauto
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisors])

open OSR.Calculus in
/-- `rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads]) rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule := { rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy with
    id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [] }

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.body
        rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  let A := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)
  have hs := L.shift (v := A) (e := q + -1) (r := P.pow A q * A⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, A])
  dsimp [A] at hs
  simp only [mul_one, hs.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hs.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) q = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H9)
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart : CalculusRule := { rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors with
    id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart]) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart])
    simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc] at h ⊢
    tauto
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors])

open OSR.Calculus in
/-- `rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads]) rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction with
    id := "integration.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors"
    description := "Binomial logarithm reduction with only the written divisors"
    conditions := [.ne (.app2 .mul (.var "g") (.app2 .add (.var "r") (.int 1))) (.int 0)] }

def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads : List HeadSemantics := rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.conditions rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.body rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.result rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "r" = r, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := r + 1) (r := P.pow (f + g * x) r * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := r + 1 + -1) (r := P.pow (f + g * x) r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  have hn2 : g * (r + 1) ≠ 0 := hc
  have hg := left_ne_zero_of_mul hn2
  have hn1 := right_ne_zero_of_mul hn2
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : r + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : r + 1 = D2 at *
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors.heads, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart : CalculusRule := { rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors with
    id := "integration.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [.ne (.app2 .mul (.var "g") (.app2 .add (.var "r") (.int 1))) (.int 0), binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart]) (by simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart])
    simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc] at h ⊢
    tauto
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (fun _ h _ _ z hz => h z (by simpa [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithWrittenDivisors, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart] using Or.inl (List.mem_singleton.mp hz) : z ∈ rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.conditions))

open OSR.Calculus in
/-- `rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart.heads, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads]) rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReductionWithBinomialLogChart_holds_off_all_cuts

def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart : CalculusRule := { rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors with
    id := "integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart"
    description := "Binomial logarithm reduction on its complex slit chart"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), binomialPowerLogSampleChart, binomialPowerLogConstantChart]
    offCutComplex := [binomialPowerLogArgument] }

def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads : List HeadSemantics := rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts :
    rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.HoldsOffAllCutsWithHeads rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads])
  · intro E _
    refine binomial_power_log_cut_thin E _ _ (fun env v h => ?_) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart]) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart])
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Expr.closed, and_assoc] at h ⊢
    tauto
  · intro E _
    exact reductionHoldsForAllExponents_of_conditions_imp
      (rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (fun _ h _ _ z hz => h z (by simpa [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithWrittenDivisors, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart] using Or.inl (List.mem_singleton.mp hz) : z ∈ rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.conditions))

open OSR.Calculus in
/-- `rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.withConstantsOffCut with id := "integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut" }

/-- The heads of `rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart.heads, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy.heads]) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyWithBinomialLogChart_holds_off_all_cuts

end OSR.Rubi
