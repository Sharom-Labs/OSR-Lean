module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Transfer an integer order between the factored quadratic and its affine factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- An integer order can be transferred without changing the branch of the other power. -/
theorem transfer_quadratic_integer_order [CharZero 𝕜] (L : InterpretationLaws I P)
    {a b c d x p : 𝕜} (k : ℤ) (X : 𝕜)
    (hrel : b * c ^ 2 + a * d ^ 2 = 0) (ha : a ≠ 0)
    (hL : P.powDefined (c + d * x) k) (hQ : P.powDefined (a + b * x ^ 2) p) :
    P.powDefined (a + b * x ^ 2) ((k : 𝕜) + p) ∧
    P.powDefined (c + -1 * d * x) k ∧ P.pow (c + -1 * d * x) k ≠ 0 ∧
    P.powDefined c (2 * (k : 𝕜)) ∧ P.powDefined a k ∧ P.pow a k ≠ 0 ∧
    P.pow c (2 * (k : 𝕜)) * (P.pow a k)⁻¹ *
      (X * P.pow (a + b * x ^ 2) ((k : 𝕜) + p) * (P.pow (c + -1 * d * x) k)⁻¹) =
      X * P.pow (c + d * x) k * P.pow (a + b * x ^ 2) p := by
  have hl := L.pow.ne_zero _ _ hL
  have hq := L.pow.ne_zero _ _ hQ
  have hc : c ≠ 0 := by
    intro hc
    have hd : d = 0 := by
      have h := hrel
      rw [hc, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
      by_contra hd
      exact mul_ne_zero ha (pow_ne_zero _ hd) h
    apply hl
    rw [hc, hd, zero_mul, add_zero]
  have fac : c ^ 2 * (a + b * x ^ 2) = a * (c + d * x) * (c + -1 * d * x) := by
    linear_combination x ^ 2 * hrel
  have hr : c + -1 * d * x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at fac
    exact mul_ne_zero (pow_ne_zero _ hc) hq fac
  have h1 := L.pow_eq_of_zpow_eq k hl (show (k : 𝕜) = k by rfl) rfl
  have h2 := L.pow_eq_of_zpow_eq (v := c) (2*k) hc
    (show 2 * (k : 𝕜) = ((2*k : ℤ) : 𝕜) by push_cast; ring) rfl
  have h3 := L.pow_eq_of_zpow_eq (v := a) k ha (show (k : 𝕜) = k by rfl) rfl
  have h4 := L.pow_eq_of_zpow_eq k hr (show (k : 𝕜) = k by rfl) rfl
  have h5 := L.shift 1 k hQ rfl (show (k : 𝕜) + p = (1 : ℤ) * p + k by push_cast; ring)
    (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2) ^ k) (by simp)
  have facK := congrArg (fun z : 𝕜 => z ^ k) fac
  simp only [mul_zpow] at facK
  rw [show (c ^ (2 : ℕ)) ^ k = c ^ (2 * k) by
    rw [zpow_mul, zpow_ofNat]] at facK
  simp only [h1.2, h2.2, h3.2, h4.2, h5.2]
  refine ⟨h5.1, h4.1, zpow_ne_zero _ hr, h2.1, h3.1, zpow_ne_zero _ ha, ?_⟩
  have haK := zpow_ne_zero k ha
  have hrK := zpow_ne_zero k hr
  generalize a ^ k = A, (c + -1 * d * x) ^ k = R, (c + d * x) ^ k = B at *
  generalize (a + b * x ^ 2) ^ k = Q, c ^ (2 * k) = C at *
  generalize P.pow (a + b * x ^ 2) p = Y at *
  field_simp
  linear_combination X * Y * facK

/-- The factorization works for zero and positive integer orders as well as negative ones. -/
def rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder : CalculusRule :=
  { rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:121"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "n"), .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.result rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hrel, ⟨k, rfl⟩, ha⟩ := hc
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  obtain ⟨hQ', hR, hR0, hC, hA, hA0, hval⟩ :=
    transfer_quadratic_integer_order L k (P.pow (e * x) m) hrel ha hL hQ
  exact ⟨⟨⟨hX, hQ'⟩, hR, hR0⟩, ⟨hC, hA, hA0⟩, hval⟩


theorem rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_real :
    rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩


theorem rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_complex :
    rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩


/-- The same transfer as Rule 056, without its order-selection test. -/
def rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder : CalculusRule :=
  { rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:71"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "n"), .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions
      rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.result rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.integrals :=
  rubi01_01_02_08Rule056XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws L

theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_real :
    rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩


theorem rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_complex :
    rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule071XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩


end OSR.Rubi
