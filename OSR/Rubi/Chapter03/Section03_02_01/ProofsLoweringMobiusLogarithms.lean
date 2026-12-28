module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Lowering arbitrary orders of logarithms of a Möbius argument
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder : CalculusRule :=
  { rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction with
    id := "integration.rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.conditions rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.body rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.result rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "n" = n, env "p" = p at *
  have H4 := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := (a + b * x) * (c + d * x)⁻¹) (e := n + -1) (r := P.pow ((a + b * x) *
      (c + d * x)⁻¹) n * ((a + b * x) * (c + d * x)⁻¹)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp3 := L.shift (v := (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))) (e := p + -1) (r := P.pow (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) p * (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))⁻¹) 1 (-1) H10 rfl (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))) (e := p + -1 * 1) (r := P.pow (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n)) p * (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))⁻¹) 1 (-1) H10 rfl (by push_cast; ring) (by simp)
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, hp4.1⟩, H7⟩, ⟨⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, H4⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have he : e ≠ 0 := fun h => lc.ln_ne _ H9 (by simp [h])
  have hx1 : P.pow ((a + b * x) * (c + d * x)⁻¹) n ≠ 0 := (L.pow_ne H8)
  have hx2 : A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn1 : a + b * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (a + b * x) * (c + d * x)⁻¹ = (a + b * x) * (1 / (c + d * x)) by field_simp,
        h, zero_mul])
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow ((a + b * x) * (c + d * x)⁻¹) n = X1 at *
  generalize I.ln (e * X1) = X2 at *
  generalize P.pow (A + B * X2) p = X3 at *
  generalize eD1 : A + B * X2 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.heads : List HeadSemantics := []

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder_holds_real : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.HoldsForAllExponentsWithHeads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.heads], fun E _ =>
    rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart : CalculusRule :=
  { rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder with
    id := "integration.rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
    conditions := [.ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "n") (.int 0)] }

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.heads : List HeadSemantics := []

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart_holds_complex : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.HoldsForAllExponentsWithHeads rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.of_implied_conditions (.of_subset (by decide))
      (rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder : CalculusRule :=
  { rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction with
    id := "integration.rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.var "b") (.int 0)] }

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.conditions rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.body rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.result rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, H4⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := n + -1) (r := P.pow (a + b * x) n * (a + b * x)⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := (P.pow (c + d * x) (-n))⁻¹ *
      (c + d * x)⁻¹) (-1) (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, inv_inv, and_true]
  have hp5 := L.shift (v := (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))) (e := p + -1) (r := P.pow (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) p * (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))⁻¹) 1 (-1) H11 rfl (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))) (e := p + -1 * 1) (r := P.pow (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n))) p * (A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)))⁻¹) 1 (-1) H11 rfl (by push_cast; ring) (by simp)
  simp only [hp5.2, hp6.2, and_true]
  have H9' := And.intro hp2.1 (inv_ne_zero (L.pow_ne H9))
  refine ⟨⟨⟨⟨⟨H8, H9'⟩, H10⟩, hp6.1⟩, (L.pow.ne_zero _ _ H9)⟩, ⟨⟨⟨⟨⟨⟨H8, H9'⟩, H10⟩, H11⟩, H4⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have he : e ≠ 0 := fun h => lc.ln_ne _ H10 (by simp [h])
  have hx1 : P.pow (a + b * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H9)
  have hx3 : A + B * I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) (-n)) ≠ 0 :=
      (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x) n = X1 at *
  generalize P.pow (c + d * x) (-n) = X2 at *
  generalize I.ln (e * X1 * X2) = X3 at *
  generalize P.pow (A + B * X3) p = X4 at *
  generalize eD1 : A + B * X3 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.heads : List HeadSemantics := []

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder_holds_real : rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.HoldsForAllExponentsWithHeads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.heads], fun E _ =>
    rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart : CalculusRule :=
  { rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder with
    id := "integration.rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "n") (.int 0)] }

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.heads : List HeadSemantics := []

private theorem two_linear_log_cut_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.conditions rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.body rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.offCutComplex := by
  intro env hc t hF
  have hfirst := hc _ (show .eq (.app2 .add (.var "n") (.var "mn")) (.int 0) ∈ rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.conditions by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart])
  have hn := hc _ (show .ne (.var "n") (.int 0) ∈ rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.conditions by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart])
  have hbody := hF.self_of_nhds
  simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction] at hbody
  read_rule at hfirst hn hbody
  have he : env "e" ≠ 0 := by
    intro h
    exact hbody.1.2 (by simp [h])
  have hm : env "mn" ≠ 0 := fun h => hn (by simpa [h] using hfirst)
  refine branchCutsAreThin_of_moves (cs := .ne (.var "e") (.int 0) :: .ne (.var "mn") (.int 0) :: rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.conditions)
    (by decide) env (fun c hm' => ?_) t hF
  simp only [List.mem_cons] at hm'
  rcases hm' with rfl | rfl | hm'
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hm
  · exact hc c hm'

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart_holds_complex : rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.HoldsForAllExponentsWithHeads rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.heads])
    (fun E _ => two_linear_log_cut_thin E)
    fun E _ => ReductionHoldsForAllExponents.of_implied_conditions (.of_subset (by decide))
      (rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))

/-- The outer order is negative and fractional, and the denominator slope is zero. -/
def lowerMobiusLogSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" then -(1 / 2) else if s = "mn" then -1
  else if s = "B" ∨ s = "d" then 0 else 1

private theorem mobius_affine_slit : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop)
    (Complex.isOpen_slitPlane.mem_nhds (by simp))

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder_instance :
    (∀ c ∈ rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real lowerMobiusLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update lowerMobiusLogSample "x" x) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, lowerMobiusLogSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    have hp : 0 < 1 + x := by linarith [show (-1 : ℝ) < x from hx]
    norm_num [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, lowerMobiusLogSample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, Real.rpow_neg_one, hp]

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart_instance :
    (∀ c ∈ rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex lowerMobiusLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.varyingVariables (Function.update lowerMobiusLogSample "x" x) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, lowerMobiusLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [mobius_affine_slit] with x hx
    norm_num [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrderOnMovingChart, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionWithArbitraryOrder, rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction, lowerMobiusLogSample,
      HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, Complex.cpow_neg_one, Complex.slitPlane_ne_zero hx, hx]

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder_instance :
    (∀ c ∈ rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real lowerMobiusLogSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update lowerMobiusLogSample "x" x) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, lowerMobiusLogSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    have hp : 0 < 1 + x := by linarith [show (-1 : ℝ) < x from hx]
    norm_num [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, lowerMobiusLogSample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, Real.rpow_neg_one, hp]

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart_instance :
    (∀ c ∈ rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex lowerMobiusLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.varyingVariables (Function.update lowerMobiusLogSample "x" x) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, lowerMobiusLogSample,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [mobius_affine_slit] with x hx
    norm_num [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrderOnMovingChart, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionWithArbitraryOrder, rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction, lowerMobiusLogSample,
      HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, Complex.cpow_neg_one, Complex.slitPlane_ne_zero hx, hx]


end OSR.Rubi
