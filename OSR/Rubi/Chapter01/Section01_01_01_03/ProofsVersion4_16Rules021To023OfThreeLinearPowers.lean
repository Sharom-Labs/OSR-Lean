module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.3 #22 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm_not_holds_real : ¬rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.HoldsForAllExponents .real := by
  intro h
  have hΦ := RealCounterexample.closed_result_defined_at_one
    rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm] at hΦ

end

/-! Rules that only undo a linear substitution. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n - p - 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1) (r := P.pow (a + b
      * x) (-n - p - 2) * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * f - b * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : n + p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn3 : ((-n - p - 2) + 1) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 2) + 1) * (b * e + -1 * a * f) = (a * f - b * e) * (n + p + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H9⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : (-n - p - 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : b * e + -1 * a * f ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 2) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (-n - p - 2) + 1 = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b
      * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1) * (a * d - b
        * c) * (a * f - b * e) * (n + p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H9)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (-n - p - 3) + 1 ≠ 0 := fun h => H9 (by linear_combination -h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD1 : (-n - p - 3) + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
