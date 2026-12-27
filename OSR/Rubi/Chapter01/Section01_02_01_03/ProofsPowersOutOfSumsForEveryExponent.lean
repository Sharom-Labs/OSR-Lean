module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowersOfFunctionsOutOfSums
import OSR.Toolkit.PowersOfXOutOfSums

/-!
# Moving a power of `x` out of a power of `b x + c x²`, for every exponent

Rubi 4.17.3.0 1.2.1.3 #26 writes `(b x + c x²)^p` as `x^p (b + c x)^p` for integers `p`. Its variant is for other exponents, too, over ℝ:

* `AbsoluteBases`: every `p` that is not an integer, with absolute values, for negative `x`, too.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, for negative `x`, too. -/
def rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases : CalculusRule := { rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting with
  id := rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))))]
  description := "Rubi 4.17.3.0 1.2.1.3 #26 for an exponent p that is not an integer, with absolute values" }

theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ p : 𝕜, (¬∃ k : ℤ, p = k) → ∀ y w : 𝕜, P.powDefined (y * w) p →
      P.powDefined (I.fn .abs y) p ∧ P.powDefined (I.fn .abs w) p ∧ P.pow (y * w) p = P.pow (I.fn .abs y) p * P.pow (I.fn .abs w) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.conditions rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.body rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.result rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hs : env "b" * x + env "c" * x ^ 2 = x * (env "b" + env "c" * x) := by ring
  rw [hs] at hF ⊢
  have hv : P.powDefined (x * (env "b" + env "c" * x)) (env "p") := by tauto
  obtain ⟨g1, g2, g3⟩ := hM _ hc _ _ hv
  have g4 := ha x
  have g5 := ha (env "b" + env "c" * x)
  refine ⟨by tauto, ?_⟩
  linear_combination -(P.pow (env "d" + env "e" * x) (env "m") * P.pow (env "f" + env "g" * x) (env "n")) * g3

theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases_holds_real : rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.HoldsForAllExponents .real := by
  refine rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases_holds_of_absolute_values InterpretationLaws.real (fun _ => trivial) fun p hp y w hv => ?_
  have h1 : 0 < y * w := pos_of_noninteger_power hv hp
  have h2 : 0 < |y| := abs_pos.2 (left_ne_zero_of_mul h1.ne')
  have h3 : 0 < |w| := abs_pos.2 (right_ne_zero_of_mul h1.ne')
  refine ⟨.inl h2, .inl h3, ?_⟩
  change (y * w) ^ p = |y| ^ p * |w| ^ p
  rw [← Real.mul_rpow h2.le h3.le, ← abs_mul, abs_of_pos h1]

/-- With `p = 1/2`, the root of `x` is the integrand. -/
def rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "f" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `b = d = f = 1`, `p = 1/2`, the others `0`, and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases_not_holds_complex : ¬rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases.body)
    (H := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p")))) (t := Complex.I) (by decide) ?_ (h rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample ?_ Complex.I ?_)
  · simp [rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample, evalWithPowers, hP, ha]
    exact one_ne_root_I
  · simp [rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBases, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv, Complex.slitPlane_ne_zero hv]

end OSR.Rubi
