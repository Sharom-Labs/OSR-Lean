module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowersOfFunctionsOutOfSums
import OSR.Toolkit.PowersOfXOutOfSums

/-!
# Moving a power of `x` out of a power of `b x + c x²`, for every exponent

Rubi 4.17.3.0 1.2.1.1 #4 writes `(b x + c x²)^p` as `x^p (b + c x)^p` for integers `p`. Its variants are for other exponents, too, over ℝ:

* `PositiveVariable`: every `p`, for `x > 0`;
* `AbsoluteBases`: every `p` that is not an integer, with absolute values, for negative `x`, too.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, for negative `x`, too. -/
def rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases : CalculusRule := { rubi01_02_01_01Rule004QuadraticPowerRewriting with
  id := rubi01_02_01_01Rule004QuadraticPowerRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))))]
  description := "Rubi 4.17.3.0 1.2.1.1 #4 for an exponent p that is not an integer, with absolute values" }

theorem rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ p : 𝕜, (¬∃ k : ℤ, p = k) → ∀ y w : 𝕜, P.powDefined (y * w) p →
      P.powDefined (I.fn .abs y) p ∧ P.powDefined (I.fn .abs w) p ∧ P.pow (y * w) p = P.pow (I.fn .abs y) p * P.pow (I.fn .abs w) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.conditions rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.body rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.result rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases, rubi01_02_01_01Rule004QuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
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
  linear_combination -1 * g3

theorem rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases_holds_real : rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.HoldsForAllExponents .real := by
  refine rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases_holds_of_absolute_values InterpretationLaws.real (fun _ => trivial) fun p hp y w hv => ?_
  have h1 : 0 < y * w := pos_of_noninteger_power hv hp
  have h2 : 0 < |y| := abs_pos.2 (left_ne_zero_of_mul h1.ne')
  have h3 : 0 < |w| := abs_pos.2 (right_ne_zero_of_mul h1.ne')
  refine ⟨.inl h2, .inl h3, ?_⟩
  change (y * w) ^ p = |y| ^ p * |w| ^ p
  rw [← Real.mul_rpow h2.le h3.le, ← abs_mul, abs_of_pos h1]

/-- With `p = 1/2`, the root of `x` is the integrand. -/
def rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "b" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `b = 1`, `p = 1/2`, the others `0`, and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases_not_holds_complex : ¬rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases.body)
    (H := (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p")))) (t := Complex.I) (by decide) ?_ (h rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample ?_ Complex.I ?_)
  · simp [rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases, rubi01_02_01_01Rule004QuadraticPowerRewriting, rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample, evalWithPowers, hP, ha]
    exact one_ne_root_I
  · simp [rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases, rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBases, rubi01_02_01_01Rule004QuadraticPowerRewriting, rubi01_02_01_01Rule004QuadraticPowerRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv, Complex.slitPlane_ne_zero hv]

/-- For `x > 0` the printed result holds for every exponent `p` over ℝ. One of `b` and `c` is positive, so that there are such `x` with `b x + c x² > 0`. -/
def rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable : CalculusRule := { rubi01_02_01_01Rule004QuadraticPowerRewriting with
  id := rubi01_02_01_01Rule004QuadraticPowerRewriting.id ++ "PositiveVariable"
  conditions := [.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.1.1 #4 for every exponent, where x > 0" }

/-- The heads `rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable_holds_real : rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.heads]) (fun E env hc t _ => ?_)
    fun E env hc t ht hF => ?_
  · simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc
    change 0 < env "b" ∨ 0 < env "c" at hc
    obtain ⟨s, h1, h2⟩ := exists_pos_of_linear hc
    refine ⟨s, h1, ?_⟩
    have h3 : ContinuousAt (fun v => env "b" * v + env "c" * v ^ 2) s := by fun_prop
    have hP : (PowerExtension.realWithHeads E).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads E).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    filter_upwards [lt_mem_nhds h1, h3.eventually (lt_mem_nhds h2)] with v h4 h5
    simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, DefinedWithPowers, evalWithPowers, hP, hD]
    exact .inl h5
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, AllConditionsHold, ConditionHolds, exprValue, true_and, and_true, Int.cast_zero] at hc
    refine L.recurrence_several_at ?_
    filter_upwards [hF, lt_mem_nhds ht] with x hF hx
    replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF
    set P := PowerExtension.realWithHeads E with hP
    simp only [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF
    have hs : env "b" * x + env "c" * x ^ 2 = x * (env "b" + env "c" * x) := by ring
    rw [hs] at hF
    have hv : 0 < x * (env "b" + env "c" * x) ∨ x * (env "b" + env "c" * x) ≠ 0 ∧ ∃ k : ℤ, env "p" = k := hF
    obtain ⟨-, f2, f3⟩ := powerMovesOut_real_values (r := 1) (p := env "p") (w := env "b" + env "c" * x) (.inl hx) (.inr (.inl hx)) (by rwa [Real.rpow_one])
    rw [Real.rpow_one, one_mul] at f3
    replace f3 : P.pow (x * (env "b" + env "c" * x)) (env "p") = P.pow x (env "p") * P.pow (env "b" + env "c" * x) (env "p") := f3
    replace f2 : P.powDefined (env "b" + env "c" * x) (env "p") := f2
    have g1 : P.powDefined x (env "p") := .inl hx
    refine ⟨fun _ => 0, (fun _ => 1), 0, fun v z => ?_, hasDerivAt_const _ _, ?_⟩
    · simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, exprValue]
    simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, TermIsDefined, exprValue, Expr.closed]
    rw [hs, f3]
    exact ⟨⟨g1, f2⟩, rfl⟩

/-- With `p = 1/2`, `(x²)^(1/2)` is the integrand. -/
def rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample : String → ℂ := fun s => if s = "c" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `c = 1`, `p = 1/2`, the others `0`, and `x = (1 + 2 i)² = -3 + 4 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable_not_holds_complex : ¬rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  refine not_holdsOffAllCutsWithHeads_complex_of_not_reductionAt rfl rfl rfl rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample (t := (1 + 2 * Complex.I) ^ 2) ?_ fun E => ⟨?_, ?_, ?_⟩
  · simp [Complex.mem_slitPlane_iff, pow_two]
  · norm_num [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · have h1 : ((1 + 2 * Complex.I) ^ 2) ^ 2 ∈ Complex.slitPlane := by rw [← pow_mul]; exact eventually_fourth_power_mem_slitPlane.self_of_nhds.1
    have h2 : ContinuousAt (fun v : ℂ => v ^ 2) ((1 + 2 * Complex.I) ^ 2) := by fun_prop
    have hP : (PowerExtension.complexWithHeads E).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads E).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    filter_upwards [h2.eventually (Complex.isOpen_slitPlane.mem_nhds h1)] with v hv
    have hv' : v ^ 2 ∈ Complex.slitPlane := hv
    have h3 : v ≠ 0 := by rintro rfl; simp at hv'
    simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample, DefinedWithPowers, evalWithPowers, hD, hP, hv', h3]
  · have hP : (PowerExtension.complexWithHeads E).pow = fun u p => u ^ p := rfl
    have h1 : (1 + 2 * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 eventually_fourth_power_mem_slitPlane.self_of_nhds.2
    have h2 : ((1 + 2 * Complex.I) ^ 2) ^ (2 : ℂ)⁻¹ * ((1 + 2 * Complex.I) ^ 2) ^ (2 : ℂ)⁻¹ = (1 + 2 * Complex.I) ^ 2 := by
      rw [← Complex.cpow_add _ _ h1, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, Complex.cpow_one]
    have h3 : ((1 + 2 * Complex.I) ^ 2) ^ 2 = (1 + 2 * Complex.I) ^ 4 := by ring
    refine not_reductionAt_of_value_ne' (fun Φ v => by simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample, evalWithPowers, assignmentWithIntegralValues, hP]) ?_
    simp [rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariable, rubi01_02_01_01Rule004QuadraticPowerRewriting, rubi01_02_01_01Rule004QuadraticPowerRewritingPositiveVariableSample, evalWithPowers, hP, h2, h3]
    exact fourth_power_root_ne

end OSR.Rubi
