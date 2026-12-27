module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
import Mathlib.Data.String.Basic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Real logarithmic reductions with the actual resonance divisors -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- No nonzero test on the order inside the logarithm is needed on the real domain. -/
def rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor : CalculusRule := { rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction with
  id := "integration.rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0)] }

def rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.conditions rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.body rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.result rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor, rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  have H1 := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD⟩, hD⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads], fun E _ => rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩


/-- No nonzero test on the order inside the logarithm is needed on the real domain. -/
def rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor : CalculusRule := { rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction with
  id := "integration.rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1))) (.int 0)] }

def rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.conditions rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.body rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.result rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor, rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  have H1 := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, ⟨H4, H5⟩, L.sinh_defined _⟩, hD⟩, hD⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads], fun E _ => rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩


/-- No nonzero test on the order inside the logarithm is needed on the real domain. -/
def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor : CalculusRule := { rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy with
  id := "integration.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.conditions rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.body rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.result rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor, rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads], fun E _ => rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩


/-- No nonzero test on the order inside the logarithm is needed on the real domain. -/
def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor : CalculusRule := { rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction with
  id := "integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.conditions rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.result rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor, rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor.heads], fun E _ => rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionWithRealResonanceDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩


end

end OSR.Rubi
