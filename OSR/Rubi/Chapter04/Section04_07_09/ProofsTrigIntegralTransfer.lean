module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Integral transfer between complementary trigonometric binomials

The product of the two source binomials is `a*c*W²`, where `W` is the
complementary sine or cosine. Its nonzero factors are consequences of the
source power domains, not extra coefficient selectors. Moving the integral
order `m` from one binomial to the other is an integer shift; the resulting
order `n-m` need not be integral or positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem trig_transfer (L : InterpretationLaws I P) {a c u v w n : 𝕜} (k : ℤ)
    (eq : u*v = a*c*w^2) (hu : P.powDefined u (k : 𝕜)) (hv : P.powDefined v n) :
    P.powDefined a (k : 𝕜) ∧ P.powDefined c (k : 𝕜) ∧
    P.powDefined w (2*(k : 𝕜)) ∧ P.powDefined v (n - (k : 𝕜)) ∧
    P.pow a (k : 𝕜) * P.pow c (k : 𝕜) * P.pow w (2*(k : 𝕜)) * P.pow v (n - (k : 𝕜)) =
      P.pow u (k : 𝕜) * P.pow v n := by
  have hU := L.pow.ne_zero _ _ hu
  have hV := L.pow.ne_zero _ _ hv
  have hprod : a*c*w^2 ≠ 0 := eq ▸ mul_ne_zero hU hV
  have hAC := left_ne_zero_of_mul hprod
  have hW : w ≠ 0 := fun h => hprod (by simp [h])
  obtain ⟨hA, ea⟩ := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (left_ne_zero_of_mul hAC) rfl rfl
  obtain ⟨hC, ec⟩ := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (right_ne_zero_of_mul hAC) rfl rfl
  obtain ⟨hw, ew⟩ := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (2*k) hW (by push_cast; ring) rfl
  obtain ⟨_, eu⟩ := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hU rfl rfl
  obtain ⟨hd, ed⟩ := L.shift (v := v) (e := n - (k : 𝕜)) (r := P.pow v n * v ^ (-k)) 1 (-k) hv rfl
    (by push_cast; ring) (by simp)
  have hpow := congrArg (fun z : 𝕜 => z ^ k) eq
  rw [mul_zpow, mul_zpow, mul_zpow, ← zpow_natCast w, ← zpow_mul w] at hpow
  change u ^ k * v ^ k = a ^ k * c ^ k * w ^ (2*k) at hpow
  refine ⟨hA, hC, hw, hd, ?_⟩
  rw [ea, ec, ew, ed, eu, ← hpow, zpow_neg]
  field_simp [zpow_ne_zero k hV]

/-- Transfer the integral source power without a test on the remaining order. -/
def rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer : CalculusRule := { rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting with
  id := "integration.rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:86"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")] }

private theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.conditions rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.body rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.result rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer, rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, k, rfl⟩ := hc
  obtain ⟨⟨hG, hu⟩, hv⟩ := hF
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2 + a*ha)
    exact L.pow.ne_zero _ _ hu (by simp [ha,hb])
  have h3 : b*d + a*c = 0 := by
    apply (mul_eq_zero.1 (?_ : a*(b*d+a*c)=0)).resolve_left ha
    linear_combination b*h1 + c*h2
  have eq : (a + b*I.sin (e+f*x))*(c + d*I.sin (e+f*x)) = a*c*I.cos (e+f*x)^2 := by
    linear_combination I.sin (e+f*x)*h1 + I.sin (e+f*x)^2*h3 - a*c*L.fn.sq (e+f*x)
  obtain ⟨ha, hc, hw, hn, ev⟩ := trig_transfer L k eq hu hv
  have hs : n + -1 * (k : 𝕜) = n - (k : 𝕜) := by ring
  rw [hs]
  refine ⟨⟨⟨hG, hw⟩, hn⟩, ⟨ha, hc⟩, ?_⟩
  linear_combination P.pow (g + h₀*x) p * ev

theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer_holds_real : rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.HoldsForAllExponents .real :=
  rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer_holds_complex : rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule088LinearPowerTimesTwoPowersOfLinearInSinRewritingByIntegralTransfer_holds_of_laws InterpretationLaws.complex

/-- Transfer the integral source power without a test on the remaining order. -/
def rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer : CalculusRule := { rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting with
  id := "integration.rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:87"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")] }

private theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.conditions rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.body rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.result rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer, rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, k, rfl⟩ := hc
  obtain ⟨⟨hG, hu⟩, hv⟩ := hF
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2 + a*ha)
    exact L.pow.ne_zero _ _ hu (by simp [ha,hb])
  have h3 : b*d + a*c = 0 := by
    apply (mul_eq_zero.1 (?_ : a*(b*d+a*c)=0)).resolve_left ha
    linear_combination b*h1 + c*h2
  have eq : (a + b*I.cos (e+f*x))*(c + d*I.cos (e+f*x)) = a*c*I.sin (e+f*x)^2 := by
    linear_combination I.cos (e+f*x)*h1 + I.cos (e+f*x)^2*h3 - a*c*L.fn.sq (e+f*x)
  obtain ⟨ha, hc, hw, hn, ev⟩ := trig_transfer L k eq hu hv
  have hs : n + -1 * (k : 𝕜) = n - (k : 𝕜) := by ring
  rw [hs]
  refine ⟨⟨⟨hG, hw⟩, hn⟩, ⟨ha, hc⟩, ?_⟩
  linear_combination P.pow (g + h₀*x) p * ev

theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer_holds_real : rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.HoldsForAllExponents .real :=
  rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer_holds_complex : rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewritingByIntegralTransfer_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
