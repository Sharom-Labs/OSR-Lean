module

public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules001To006OfXPower
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules007To008OfXPowerAndTwoQuadraticBinomialPowersAndQuadraticBinomialByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Recurrences that raise the quadratic power

The shifts are integral identities on defined powers, irrespective of the original
exponents. In particular, a defined power of `g * x` already forces `g ≠ 0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


def rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:5"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H3, H4, hn1⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H1 : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : 2 * a * b * g * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * g * (p + 1) = 2 * a * b * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H1)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:6"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,  List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H3, H9, hn2⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hg : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : 2 * b * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * b * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:7"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) [CharZero 𝕜] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hs, h2⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg : g ≠ 0 := left_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hX, hAi⟩, hC⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hAi⟩, hCi⟩, Or.inl ⟨⟨⟨ha, hg⟩, hs⟩, h2⟩⟩,
    Or.inl ⟨⟨ha, hs⟩, h2⟩⟩, ?_⟩⟩
  refine (((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul _).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).mul_const
      _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) q = V
  generalize hs' : b * c + -(a * d) = s at *
  generalize hz : a + b * t ^ 2 = z at hA0 ⊢
  generalize hw : c + d * t ^ 2 = w at hC0 ⊢
  field_simp
  subst hs' hz hw
  ring

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

open OSR.FractionalPower.RealCounterexample in
section

private theorem real_squares_sample : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem complex_squares_sample :
    ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff]))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_real :
    ¬ rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi
    subst i; rfl
  · real_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, FieldInterpretation.real]
  · filter_upwards [real_squares_sample, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    real_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, hx, hv, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_complex :
    ¬ rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi
    subst i; rfl
  · complex_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction]
  · filter_upwards [complex_squares_sample, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, hx, hv, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, env, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction]

end

end OSR.Rubi
