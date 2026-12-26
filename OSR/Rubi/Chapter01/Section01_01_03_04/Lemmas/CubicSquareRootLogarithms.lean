module

public import OSR.HeadSemantics
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealCubicBinomialSquareRoot
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

/-!
# `x/((a + b x³) √(c + d x³))` over ℝ with real logarithms

The antiderivatives for `a d = 4 b c`, and for `b² c² - 20 a b c d - 8 a² d² = 0` with the binomials exchanged. Two of the printed inverse
hyperbolic tangents have no real value where their arguments pass `±1`; the logarithms here do.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

def cubicSquareRootFourIntegrand : Expr := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))

def cubicSquareRootFourPositiveConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]

def cubicSquareRootFourPositiveForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 2) (.pow (.int 2) (.pow (.int 3) (.int (-1))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))))))) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.int (-1)))))))))

theorem cubic_square_root_four_positive_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootFourIntegrand)
    (hr : r.result = cubicSquareRootFourPositiveForm) (hc : r.conditions = cubicSquareRootFourPositiveConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootFourPositiveConditions cubicSquareRootFourIntegrand cubicSquareRootFourPositiveForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootFourPositiveConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourPositiveForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  have β3 : ((2 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 2 := (rpow_thirds two_pos).2.2.1
  have β0 : (2 : ℝ) ^ (3⁻¹ : ℝ) ≠ 0 := (rpow_thirds two_pos).2.2.2.2.ne'
  have R2 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have R0 : √3 ≠ (0 : ℝ) := by positivity
  obtain ⟨-, h, c1, a0, b0, d0⟩ := hc
  have c0 : c ≠ 0 := c1.ne'
  have s0 : 0 < √(c) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(c) ^ 2 = c := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ c := by linarith
  have k2 : 0 < (d * c⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (d * c⁻¹ * (((d * c⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * c = d := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < c + d * v ^ 3 ∧ a + b * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < c + d * v ^ 3 ∧ a + b * v ^ 3 ≠ 0) =>
    real_cubic_square_root_four_logarithms β3 R2 s0 s2 hκ b0 c0 d0 (show 4 * b * c = a * d by linear_combination h) hv.1 hv.2
  simp only [e2] at key ⊢
  generalize (2 : ℝ) ^ (3⁻¹ : ℝ) = β at *
  generalize √3 = R at *
  generalize √(c) = s at *
  generalize hk : d * c⁻¹ * (((d * c⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, Q0, E0, -⟩ := key v hv
  have hv0 := hv.1.le
  have n9 : 9 * β ^ 2 * b * s ≠ 0 := by positivity
  have w1 := w0.ne'
  have p1 : 0 < 1 + √(c + d * v ^ 3) * s⁻¹ := by positivity
  simp only [c0, hs, hv0, k2, k4, s1, R0, n9, w1, p1, Q0, E0, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 3 by norm_num, ne_eq, not_false_eq_true, and_self]

def cubicSquareRootFourNegativeConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int 0) (.var "c"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]

def cubicSquareRootFourNegativeForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.int (-1)))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1)))))) (.int (-1)))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1)))))))))

theorem cubic_square_root_four_negative_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootFourIntegrand)
    (hr : r.result = cubicSquareRootFourNegativeForm) (hc : r.conditions = cubicSquareRootFourNegativeConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootFourNegativeConditions cubicSquareRootFourIntegrand cubicSquareRootFourNegativeForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootFourNegativeConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourNegativeForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  have one (z : ℝ) (hz : 1 - z ^ 2 ≠ 0) : 1 - z ≠ 0 ∧ (1 + z) * (1 - z)⁻¹ ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring] at hz
    exact ⟨right_ne_zero_of_mul hz, mul_ne_zero (left_ne_zero_of_mul hz) (inv_ne_zero (right_ne_zero_of_mul hz))⟩
  have β3 : ((2 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 2 := (rpow_thirds two_pos).2.2.1
  have β0 : (2 : ℝ) ^ (3⁻¹ : ℝ) ≠ 0 := (rpow_thirds two_pos).2.2.2.2.ne'
  have R2 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have R0 : √3 ≠ (0 : ℝ) := by positivity
  obtain ⟨-, h, c1, a0, b0, d0⟩ := hc
  have c0 : c ≠ 0 := c1.ne
  have s0 : 0 < √(-1 * c) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(-1 * c) ^ 2 = -1 * c := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ -1 * c := by linarith
  have k2 : 0 < (d * c⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (d * c⁻¹ * (((d * c⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * c = d := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < c + d * v ^ 3 ∧ a + b * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < c + d * v ^ 3 ∧ a + b * v ^ 3 ≠ 0) =>
    real_cubic_square_root_four_arctan_logarithms β3 R2 s0 (by rw [s2]; ring) hκ b0 c0 d0 (show 4 * b * c = a * d by linear_combination h) hv.1 hv.2
  simp only [e2] at key ⊢
  generalize (2 : ℝ) ^ (3⁻¹ : ℝ) = β at *
  generalize √3 = R at *
  generalize √(-1 * c) = s at *
  generalize hk : d * c⁻¹ * (((d * c⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, h2, h3, -⟩ := key v hv
  have hv0 := hv.1.le
  have n9 : 9 * β ^ 2 * b * s ≠ 0 := by positivity
  have w1 := w0.ne'
  have p1 : 0 < 1 + √(c + d * v ^ 3) * s⁻¹ := by positivity
  simp only [c0, hs, hv0, k2, k4, s1, R0, n9, w1, p1, (one _ h2).1, (one _ h2).2, (one _ h3).1, (one _ h3).2, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 3 by norm_num, ne_eq, not_false_eq_true, and_self]

def cubicSquareRootTwentyIntegrand : Expr := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))

def cubicSquareRootTwentyPositivePositiveRatioConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)]

def cubicSquareRootTwentyPositivePositiveRatioForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 4) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .add (.int 4) (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))))))) (.pow (.app2 .mul (.int 12) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))))

theorem cubic_square_root_twenty_positive_positive_ratio_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootTwentyIntegrand)
    (hr : r.result = cubicSquareRootTwentyPositivePositiveRatioForm) (hc : r.conditions = cubicSquareRootTwentyPositivePositiveRatioConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootTwentyPositivePositiveRatioConditions cubicSquareRootTwentyIntegrand cubicSquareRootTwentyPositivePositiveRatioForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootTwentyPositivePositiveRatioConditions, cubicSquareRootTwentyIntegrand, cubicSquareRootTwentyPositivePositiveRatioForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  obtain ⟨-, h, a1, c0, d0, b0, r1⟩ := hc
  have a0 : a ≠ 0 := a1.ne'
  have n6 : 6 * a * d ≠ 0 := by positivity
  simp only [e2] at h r1 ⊢
  have hr : ((b * c - 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 := by field_simp; linear_combination h
  have h' : 6 * (a * d) * ((b * c - 10 * a * d) * (6 * a * d)⁻¹) = b * c - 10 * (a * d) := by field_simp
  generalize (b * c - 10 * a * d) * (6 * a * d)⁻¹ = r at *
  have p0 : 0 < √(r) := Real.sqrt_pos.2 (by linarith)
  have p2 : √(r) ^ 2 = r := Real.sq_sqrt (by linarith)
  have pr0 : 0 ≤ r := by linarith
  have q2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √(2 : ℝ) := by positivity
  have s0 : 0 < √(a) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(a) ^ 2 = a := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ a := by linarith
  have k2 : 0 < (b * a⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * a = b := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0) =>
    real_cubic_square_root_twenty_logarithms (σ := 1) (by norm_num) (by rw [p2]; ring) hr q2 p0 q0 s0 (by rw [s2]; ring) hκ a0 b0 d0 h' hv.1 hv.2
  generalize √(r) = p at *
  generalize √(2 : ℝ) = q at *
  generalize √(a) = s at *
  generalize hk : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, y0, B0, A0, N0, -⟩ := key v hv
  have hv0 := hv.1.le
  have w1 := w0.ne'
  have p1 := p0.ne'
  have q1 := q0.ne'
  have n1 : q * s * d ≠ 0 := by positivity
  have n2 : q * p ^ 3 ≠ 0 := by positivity
  have n3 : 3 * p ^ 3 ≠ 0 := by positivity
  have n4 : 2 * p ^ 3 ≠ 0 := by positivity
  have n5 : 12 * p ≠ 0 := by positivity
  have n7 : 3 * p ≠ 0 := by positivity
  have n8 : q * (√(a + b * v ^ 3) * s⁻¹) ≠ 0 := by positivity
  simp only [a0, c0, d0, n6, hs, pr0, hv0, k2, k4, s1, w1, p1, q1, n1, n2, n3, n4, n5, n7, n8, y0, B0, A0, N0, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
    ne_eq, not_false_eq_true, and_self]

def cubicSquareRootTwentyPositiveNegativeRatioConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))]

def cubicSquareRootTwentyPositiveNegativeRatioForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 6) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))))

theorem cubic_square_root_twenty_positive_negative_ratio_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootTwentyIntegrand)
    (hr : r.result = cubicSquareRootTwentyPositiveNegativeRatioForm) (hc : r.conditions = cubicSquareRootTwentyPositiveNegativeRatioConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootTwentyPositiveNegativeRatioConditions cubicSquareRootTwentyIntegrand cubicSquareRootTwentyPositiveNegativeRatioForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootTwentyPositiveNegativeRatioConditions, cubicSquareRootTwentyIntegrand, cubicSquareRootTwentyPositiveNegativeRatioForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  have one (z : ℝ) (hz : 1 - z ^ 2 ≠ 0) : 1 - z ≠ 0 ∧ (1 + z) * (1 - z)⁻¹ ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring] at hz
    exact ⟨right_ne_zero_of_mul hz, mul_ne_zero (left_ne_zero_of_mul hz) (inv_ne_zero (right_ne_zero_of_mul hz))⟩
  obtain ⟨-, h, a1, c0, d0, b0, r1⟩ := hc
  have a0 : a ≠ 0 := a1.ne'
  have n6 : 6 * a * d ≠ 0 := by positivity
  simp only [e2] at h r1 ⊢
  have hr : ((b * c - 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 := by field_simp; linear_combination h
  have h' : 6 * (a * d) * ((b * c - 10 * a * d) * (6 * a * d)⁻¹) = b * c - 10 * (a * d) := by field_simp
  generalize (b * c - 10 * a * d) * (6 * a * d)⁻¹ = r at *
  have p0 : 0 < √(-1 * r) := Real.sqrt_pos.2 (by linarith)
  have p2 : √(-1 * r) ^ 2 = -1 * r := Real.sq_sqrt (by linarith)
  have pr0 : 0 ≤ -1 * r := by linarith
  have q2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √(2 : ℝ) := by positivity
  have s0 : 0 < √(a) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(a) ^ 2 = a := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ a := by linarith
  have k2 : 0 < (b * a⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * a = b := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0) =>
    real_cubic_square_root_twenty_arctan_logarithms (σ := -1) (by norm_num) p2 hr q2  q0 s0 (by rw [s2]; ring) hκ a0 b0 d0 h' hv.1 hv.2
  simp only [e2] at key
  generalize √(-1 * r) = p at *
  generalize √(2 : ℝ) = q at *
  generalize √(a) = s at *
  generalize hk : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, h2, h3, -⟩ := key v hv
  have hv0 := hv.1.le
  have w1 := w0.ne'
  have p1 := p0.ne'
  have q1 := q0.ne'
  have n1 : q * s * d ≠ 0 := by positivity
  have n2 : q * p ^ 3 ≠ 0 := by positivity
  have n3 : 3 * p ^ 3 ≠ 0 := by positivity
  have n4 : 2 * p ^ 3 ≠ 0 := by positivity
  have n5 : 6 * p ≠ 0 := by positivity
  have n7 : 3 * p ≠ 0 := by positivity
  have n8 : q * (√(a + b * v ^ 3) * s⁻¹) ≠ 0 := by positivity
  simp only [a0, c0, d0, n6, hs, pr0, hv0, k2, k4, s1, w1, p1, q1, n1, n2, n3, n4, n5, n7, n8, (one _ h2).1, (one _ h2).2, (one _ h3).1, (one _ h3).2, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
    ne_eq, not_false_eq_true, and_self]

def cubicSquareRootTwentyNegativePositiveRatioConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)]

def cubicSquareRootTwentyNegativePositiveRatioForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 6) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))))

theorem cubic_square_root_twenty_negative_positive_ratio_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootTwentyIntegrand)
    (hr : r.result = cubicSquareRootTwentyNegativePositiveRatioForm) (hc : r.conditions = cubicSquareRootTwentyNegativePositiveRatioConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootTwentyNegativePositiveRatioConditions cubicSquareRootTwentyIntegrand cubicSquareRootTwentyNegativePositiveRatioForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootTwentyNegativePositiveRatioConditions, cubicSquareRootTwentyIntegrand, cubicSquareRootTwentyNegativePositiveRatioForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  have one (z : ℝ) (hz : 1 - z ^ 2 ≠ 0) : 1 - z ≠ 0 ∧ (1 + z) * (1 - z)⁻¹ ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring] at hz
    exact ⟨right_ne_zero_of_mul hz, mul_ne_zero (left_ne_zero_of_mul hz) (inv_ne_zero (right_ne_zero_of_mul hz))⟩
  obtain ⟨-, h, a1, c0, d0, b0, r1⟩ := hc
  have a0 : a ≠ 0 := a1.ne
  have n6 : 6 * a * d ≠ 0 := by positivity
  simp only [e2] at h r1 ⊢
  have hr : ((b * c - 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 := by field_simp; linear_combination h
  have h' : 6 * (a * d) * ((b * c - 10 * a * d) * (6 * a * d)⁻¹) = b * c - 10 * (a * d) := by field_simp
  generalize (b * c - 10 * a * d) * (6 * a * d)⁻¹ = r at *
  have p0 : 0 < √(r) := Real.sqrt_pos.2 (by linarith)
  have p2 : √(r) ^ 2 = r := Real.sq_sqrt (by linarith)
  have pr0 : 0 ≤ r := by linarith
  have q2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √(2 : ℝ) := by positivity
  have s0 : 0 < √(-1 * a) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(-1 * a) ^ 2 = -1 * a := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ -1 * a := by linarith
  have k2 : 0 < (b * a⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * a = b := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0) =>
    real_cubic_square_root_twenty_arctan_logarithms (σ := 1) (by norm_num) (by rw [p2]; ring) hr q2  q0 s0 s2 hκ a0 b0 d0 h' hv.1 hv.2
  simp only [e2] at key
  generalize √(r) = p at *
  generalize √(2 : ℝ) = q at *
  generalize √(-1 * a) = s at *
  generalize hk : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, h2, h3, -⟩ := key v hv
  have hv0 := hv.1.le
  have w1 := w0.ne'
  have p1 := p0.ne'
  have q1 := q0.ne'
  have n1 : q * s * d ≠ 0 := by positivity
  have n2 : q * p ^ 3 ≠ 0 := by positivity
  have n3 : 3 * p ^ 3 ≠ 0 := by positivity
  have n4 : 2 * p ^ 3 ≠ 0 := by positivity
  have n5 : 6 * p ≠ 0 := by positivity
  have n7 : 3 * p ≠ 0 := by positivity
  have n8 : q * (√(a + b * v ^ 3) * s⁻¹) ≠ 0 := by positivity
  simp only [a0, c0, d0, n6, hs, pr0, hv0, k2, k4, s1, w1, p1, q1, n1, n2, n3, n4, n5, n7, n8, (one _ h2).1, (one _ h2).2, (one _ h3).1, (one _ h3).2, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
    ne_eq, not_false_eq_true, and_self]

def cubicSquareRootTwentyNegativeNegativeRatioConditions : List Condition := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))]

def cubicSquareRootTwentyNegativeNegativeRatioForm : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 4) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .add (.int 4) (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))))))) (.pow (.app2 .mul (.int 12) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))))

theorem cubic_square_root_twenty_negative_negative_ratio_logarithms_hold_real {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootTwentyIntegrand)
    (hr : r.result = cubicSquareRootTwentyNegativeNegativeRatioForm) (hc : r.conditions = cubicSquareRootTwentyNegativeNegativeRatioConditions) (he : r.excluded = []) (ho : r.offCutReal = []) : r.HoldsForAllExponentsWithHeads [] .real := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" cubicSquareRootTwentyNegativeNegativeRatioConditions cubicSquareRootTwentyIntegrand cubicSquareRootTwentyNegativeNegativeRatioForm
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [cubicSquareRootTwentyNegativeNegativeRatioConditions, cubicSquareRootTwentyIntegrand, cubicSquareRootTwentyNegativeNegativeRatioForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [inv_three_int_or_iff, pr, p3, ar, ad, realWithHeads_lt, lr, ld, sq, sr, true_and, and_true] at hc hF ⊢
  have e2 : ∀ u v : ℝ, u + -1 * v = u - v := fun u v => by ring
  obtain ⟨-, h, a1, c0, d0, b0, r1⟩ := hc
  have a0 : a ≠ 0 := a1.ne
  have n6 : 6 * a * d ≠ 0 := by positivity
  simp only [e2] at h r1 ⊢
  have hr : ((b * c - 10 * a * d) * (6 * a * d)⁻¹) ^ 2 = 3 := by field_simp; linear_combination h
  have h' : 6 * (a * d) * ((b * c - 10 * a * d) * (6 * a * d)⁻¹) = b * c - 10 * (a * d) := by field_simp
  generalize (b * c - 10 * a * d) * (6 * a * d)⁻¹ = r at *
  have p0 : 0 < √(-1 * r) := Real.sqrt_pos.2 (by linarith)
  have p2 : √(-1 * r) ^ 2 = -1 * r := Real.sq_sqrt (by linarith)
  have pr0 : 0 ≤ -1 * r := by linarith
  have q2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √(2 : ℝ) := by positivity
  have s0 : 0 < √(-1 * a) := Real.sqrt_pos.2 (by linarith)
  have s2 : √(-1 * a) ^ 2 = -1 * a := Real.sq_sqrt (by linarith)
  have s1 := s0.ne'
  have hs : 0 ≤ -1 * a := by linarith
  have k2 : 0 < (b * a⁻¹) ^ 2 := by positivity
  obtain ⟨k3, -, k4⟩ := (rpow_thirds k2).2.2
  replace k4 := k4.ne'
  have hκ : (b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹) ^ 3 * a = b := by
    rw [mul_pow, inv_pow, k3]; field_simp
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨lt_of_le_of_ne h1 fun e => h2 (by rw [← e, Real.sqrt_zero, mul_zero]), left_ne_zero_of_mul h2⟩ : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0)
  have key := fun v (hv : 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0) =>
    real_cubic_square_root_twenty_logarithms (σ := -1) (by norm_num) p2 hr q2 p0 q0 s0 s2 hκ a0 b0 d0 h' hv.1 hv.2
  generalize √(-1 * r) = p at *
  generalize √(2 : ℝ) = q at *
  generalize √(-1 * a) = s at *
  generalize hk : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ (3⁻¹ : ℝ))⁻¹ = κ at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2.2.2, rfl, near.mono fun v hv => ⟨?_, by ring⟩⟩
  obtain ⟨w0, y0, B0, A0, N0, -⟩ := key v hv
  have hv0 := hv.1.le
  have w1 := w0.ne'
  have p1 := p0.ne'
  have q1 := q0.ne'
  have n1 : q * s * d ≠ 0 := by positivity
  have n2 : q * p ^ 3 ≠ 0 := by positivity
  have n3 : 3 * p ^ 3 ≠ 0 := by positivity
  have n4 : 2 * p ^ 3 ≠ 0 := by positivity
  have n5 : 12 * p ≠ 0 := by positivity
  have n7 : 3 * p ≠ 0 := by positivity
  have n8 : q * (√(a + b * v ^ 3) * s⁻¹) ≠ 0 := by positivity
  simp only [a0, c0, d0, n6, hs, pr0, hv0, k2, k4, s1, w1, p1, q1, n1, n2, n3, n4, n5, n7, n8, y0, B0, A0, N0, show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
    ne_eq, not_false_eq_true, and_self]

end OSR.Rubi
