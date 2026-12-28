module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Arbitrary logarithm orders in the binomial recurrence with a monomial weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder : CalculusRule :=
  { rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction with
    id := "integration.rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:12"
    conditions := [.or (.int (.var "n")) (.gt (.var "f") (.int 0)), .ne (.var "m") (.int (-1))] }

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart : CalculusRule :=
  { rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder with
    id := "integration.rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:12"
    conditions := [.or (.int (.var "n")) (.gt (.var "f") (.int 0)), .ne (.var "m") (.int (-1)),
      .ne (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "p")) (.int 0)] }

private theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (scalePos : ∀ f x n, I.lt 0 f → P.powDefined x n → P.powDefined (f*x) n)
    (cs : List Condition)
    (hc' : ∀ env, AllConditionsHold I P env cs →
      ((∃ k : ℤ, env "n" = k) ∨ I.lt 0 (env "f")) ∧ env "m" ≠ -1) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hc := hc' env hc
  clear hc'
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨hscale, H1⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hx := L.pow.ne_zero _ _ H11
  have hfn : P.powDefined (f*x) n := by
    rcases hscale with ⟨k, rfl⟩ | hf
    · exact L.pow.int_defined _ k (mul_ne_zero H2 hx)
    · exact scalePos f x n hf H11
  obtain ⟨hFn, hfnEq⟩ := L.alg.mul_base f x n hscale hfn H11
  obtain ⟨hSum, hSumEq⟩ := L.alg.add _ _ _ H10 hfn
  rw [hfnEq] at hSumEq
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hSumEq]
  have hp7 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p * (d + e
      * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hq := L.shift (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p))
    (e := q + -1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) q *
      (a + b * I.ln (c * P.pow (d + e * P.pow x n) p))⁻¹) 1 (-1) H14 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [mul_one, hq.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : P.pow f n * (m + 1) ≠ 0 := by
    rw [show P.pow f n * (m + 1) = P.pow f n * (m + 1) by ring]
    exact mul_ne_zero ((L.pow_ne hFn)) (hn1)
  refine ⟨⟨⟨hSum, ⟨⟨H11, H12⟩, H13⟩, hq.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨H11, H12⟩, H13⟩, H14⟩, hn2⟩, hFn, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow f n ≠ 0 := (L.pow_ne hFn)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow f n = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize P.pow (a + b * X5) q = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.heads : List HeadSemantics := []

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder_holds_real : rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) powDefined_pos_mul_real _
      (by intro env hc; simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder] at hc; read_rule at hc; exact hc)⟩

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.heads : List HeadSemantics := []

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart_holds_complex : rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.heads])
      (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
        rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) powDefined_pos_mul_complex _
          (by intro env hc; simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart] at hc; read_rule at hc; exact ⟨hc.1, hc.2.1⟩)

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder : CalculusRule :=
  { rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy with
    id := "integration.rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:9"
    conditions := [.or (.int (.var "n")) (.gt (.var "f") (.int 0)), .ne (.var "m") (.int (-1))] }

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart : CalculusRule :=
  { rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder with
    id := "integration.rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:9"
    conditions := [.or (.int (.var "n")) (.gt (.var "f") (.int 0)), .ne (.var "m") (.int (-1)),
      .ne (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "p")) (.int 0)] }

private theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (scalePos : ∀ f x n, I.lt 0 f → P.powDefined x n → P.powDefined (f*x) n)
    (cs : List Condition)
    (hc' : ∀ env, AllConditionsHold I P env cs →
      ((∃ k : ℤ, env "n" = k) ∨ I.lt 0 (env "f")) ∧ env "m" ≠ -1) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  have hc := hc' env hc
  clear hc'
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨hscale, H1⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hx := L.pow.ne_zero _ _ H11
  have hfn : P.powDefined (f*x) n := by
    rcases hscale with ⟨k, rfl⟩ | hf
    · exact L.pow.int_defined _ k (mul_ne_zero H2 hx)
    · exact scalePos f x n hf H11
  obtain ⟨hFn, hfnEq⟩ := L.alg.mul_base f x n hscale hfn H11
  obtain ⟨hSum, hSumEq⟩ := L.alg.add _ _ _ H10 hfn
  rw [hfnEq] at hSumEq
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hSumEq]
  have hp7 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p * (d + e
      * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hq := L.shift (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p))
    (e := q + -1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) q *
      (a + b * I.ln (c * P.pow (d + e * P.pow x n) p))⁻¹) 1 (-1) H14 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [mul_one, hq.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : P.pow f n * (m + 1) ≠ 0 := by
    rw [show P.pow f n * (m + 1) = P.pow f n * (m + 1) by ring]
    exact mul_ne_zero ((L.pow_ne hFn)) (hn1)
  refine ⟨⟨⟨hSum, ⟨⟨H11, H12⟩, H13⟩, hq.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨H11, H12⟩, H13⟩, H14⟩, hn2⟩, hFn, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow f n ≠ 0 := (L.pow_ne hFn)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow f n = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize P.pow (a + b * X5) q = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.heads : List HeadSemantics := []

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder_holds_real : rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) powDefined_pos_mul_real _
      (by intro env hc; simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder] at hc; read_rule at hc; exact hc)⟩

def rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.heads : List HeadSemantics := []

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart_holds_complex : rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.heads])
      (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
        rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) powDefined_pos_mul_complex _
          (by intro env hc; simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart] at hc; read_rule at hc; exact ⟨hc.1, hc.2.1⟩)

/-- A half binomial order, zero monomial order, and outer logarithm order `−1/2`, near `x=1`. -/
def binomialWeightOrderSample {K : Type} [Field K] (s : String) : K :=
  if s = "q" then -(1/2) else if s = "n" then 1/2 else if s = "m" ∨ s = "b" then 0 else 1

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder_instance_real :
    (∀ c ∈ rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real binomialWeightOrderSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update binomialWeightOrderSample "x" x) rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder.body := by
  have hX : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := lt_mem_nhds (by norm_num)
  have hY : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1+x^(1/2 : ℝ) :=
    hX.mono fun _ hx => add_pos zero_lt_one (Real.rpow_pos_of_pos hx _)
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder, binomialWeightOrderSample, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real]
  · filter_upwards [hX, hY] with x hx hy
    norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction, binomialWeightOrderSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, hx, hy]

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart_instance_complex :
    (∀ c ∈ rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex binomialWeightOrderSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.varyingVariables
      (Function.update binomialWeightOrderSample "x" x) (undefinedOnBranchCutsOf rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.body rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart.offCutComplex) := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hY : ∀ᶠ x : ℂ in 𝓝 1, 1+x^(1/2 : ℂ) ∈ Complex.slitPlane :=
    (continuousAt_const.add (continuousAt_cpow_const (by simp : (1 : ℂ) ∈ Complex.slitPlane))).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_cpow, Complex.mem_slitPlane_iff]))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart, binomialWeightOrderSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex]
  · filter_upwards [hX, hY] with x hx hy
    norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrderOnMovingChart, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionAtAnyLogOrder, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction, binomialWeightOrderSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.cpow_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, undefinedOnBranchCutsOf, hx, hy, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hy]

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder_instance_real :
    (∀ c ∈ rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real binomialWeightOrderSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update binomialWeightOrderSample "x" x) rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder.body := by
  have hX : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := lt_mem_nhds (by norm_num)
  have hY : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1+x^(1/2 : ℝ) :=
    hX.mono fun _ hx => add_pos zero_lt_one (Real.rpow_pos_of_pos hx _)
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder, binomialWeightOrderSample, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real]
  · filter_upwards [hX, hY] with x hx hy
    norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy, binomialWeightOrderSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, hx, hy]

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart_instance_complex :
    (∀ c ∈ rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex binomialWeightOrderSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.varyingVariables
      (Function.update binomialWeightOrderSample "x" x) (undefinedOnBranchCutsOf rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.body rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart.offCutComplex) := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hY : ∀ᶠ x : ℂ in 𝓝 1, 1+x^(1/2 : ℂ) ∈ Complex.slitPlane :=
    (continuousAt_const.add (continuousAt_cpow_const (by simp : (1 : ℂ) ∈ Complex.slitPlane))).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_cpow, Complex.mem_slitPlane_iff]))
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart, binomialWeightOrderSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex]
  · filter_upwards [hX, hY] with x hx hy
    norm_num [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrderOnMovingChart, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopyAtAnyLogOrder, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy, binomialWeightOrderSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.cpow_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, undefinedOnBranchCutsOf, hx, hy, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hy]

end OSR.Rubi
