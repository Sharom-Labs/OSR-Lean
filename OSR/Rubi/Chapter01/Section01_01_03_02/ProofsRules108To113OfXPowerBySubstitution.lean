module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.BinomialRuleCopies
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.var "x")))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 19331
  description := "RUBI 1.1.3.2 #83"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#83"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.body
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.integrals rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hD, hN, hA⟩ := hF
  simp only [K.pow_neg_one]
  have hT : Tendsto (fun u : 𝕜 => u * c⁻¹) (𝓝 (c * t)) (𝓝 t) := by
    have h : Tendsto (fun u : 𝕜 => u * c⁻¹) (𝓝 (c * t)) (𝓝 (c * t * c⁻¹)) :=
      tendsto_id.mul_const c⁻¹
    rwa [show c * t * c⁻¹ = t by field_simp] at h
  have hcu : ∀ u : 𝕜, c * (u * c⁻¹) = u := fun u => by field_simp
  refine ⟨⟨⟨Or.inl hcs, (hT.eventually hD).mono fun u hu => by rwa [mul_assoc]⟩,
    (hT.eventually hN).mono fun u hu => by rwa [hcu] at hu,
    (hT.eventually hA).mono fun u hu => by rwa [hcu] at hu⟩, fun Φ hΦ => ⟨Or.inl hcs, ?_⟩⟩
  convert (hΦ.comp t ((hasDerivAt_id' t).const_mul c)).const_mul c⁻¹ using 1
  · rfl
  rw [show d * (c * t) * c⁻¹ = d * t by field_simp]
  field_simp

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_complex : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase : CalculusRule := { rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy with
  id := "integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase"
  shape := .antideriv
  result := .app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")))
    (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))
  integrals := []
  conditions := [.eq (.var "p") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  description := "RUBI 1.1.3.2 #83: power primitive at p=0" }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase : CalculusRule := { rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase with
  id := "integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase"
  result := .app2 .mul (Toolkit.halfLogarithmOfSquare (.var "x")) (.pow (.var "d") (.int (-1)))
  conditions := [.eq (.var "p") (.int 0), .eq (.var "m") (.int (-1))]
  description := "RUBI 1.1.3.2 #83: logarithmic endpoint on both real half-lines" }

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.body
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hcs t hF
  have ep := hcs rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.conditions[0]! (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase])
  have em := hcs rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.conditions[1]! (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase])
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, Condition.Holds, Defined, eval] at ep em
  have h := hF.self_of_nhds
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower,
    Defined, eval, em, Toolkit.toInt_real_neg_one] at h
  have hd : env "d" ≠ 0 := by grind
  have ht : t ≠ 0 := by grind
  have pos := mul_self_pos.mpr ht
  have logDef : ∀ x, FieldInterpretation.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, DerivativeLaws.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower,
    Toolkit.halfLogarithmOfSquare, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, ep, em, Toolkit.toInt_real_neg_one, Toolkit.toInt_real_zero, logDef, logOk, pos, hd]
  field_simp
  ring

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase_not_holds_complex_integer_exponents : ¬ rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.body
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.result
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "d" then 1 else 0
  have hm : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hz : FieldInterpretation.complex.toInt? (0 : ℂ) = some 0 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, Condition.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower,
      Defined, eval, env, hv, hm, hz])
  apply Section01_01.complex_half_log_sq_not_continuousAt_I
  convert hc.2.continuousAt using 1
  funext v
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, Toolkit.halfLogarithmOfSquare, eval, env, hm]
  rfl

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    (C : DerivativeLaws I) : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.body
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm] at h0
  have ep := hcs rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.conditions[0]! (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase])
  have guard := hcs rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.conditions[1]! (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase])
  have em := (I.toInt?_eq _ _).mp hm
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, Condition.Holds, Defined, eval, em] at ep guard
  have read : I.toInt? ((m : 𝕜) + -1) = some (m + -1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have zero : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm] at h0
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, IsDifferentiable, derivativeExpr,
    eval, Expr.varList, em, ep, FieldInterpretation.toInt?_cast, read, neg, zero]
  all_goals try solve | grind -ring
  have hD := Toolkit.intCast_mul_zpow_pred_mul_self (env "d" * t) m (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
  apply mul_right_cancel₀ guard
  rw [mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one]
  linear_combination -hD

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.Holds .real := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_complex_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.Holds .complex := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 1200000 in
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.body
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise C _ Toolkit.xTimesBinomialPowerTimesReciprocalExponent Toolkit.twoBinomialPowersWithPMinusOne Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hp] at h0
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have pos := hcs (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy])
  have hpos : 0 < p := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, ep] using pos)
  have guard := hcs rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.conditions[1]! (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy])
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Condition.Holds, Defined, eval, em, en, ep] at guard
  have read (k : ℤ) : I.toInt? ((k : 𝕜) + -1) = some (k + -1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have neg2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.xTimesBinomialPowerTimesReciprocalExponent, Toolkit.twoBinomialPowersWithPMinusOne, Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP, Toolkit.reciprocalOfMPlusOnePlusNTimesP, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, IsDifferentiable, derivativeExpr,
    eval, Expr.varList, em, en, ep, FieldInterpretation.toInt?_cast, read, neg, neg2]
  all_goals try solve | grind -ring
  have hD := Toolkit.intCast_mul_zpow_pred_mul_self (env "d" * t) m (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
  have hC := Toolkit.intCast_mul_zpow_pred_mul_self (env "c" * t) n (fun h => mul_ne_zero (h0.2.1 h).1 (h0.2.1 h).2)
  have hU := Toolkit.zpow_pred_mul_self (env "a" + env "b" * (env "c" * t)^n) p hpos.ne' h0.2.2
  apply mul_right_cancel₀ guard
  rw [add_mul, mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one, mul_right_comm (_ * _ * _⁻¹),
    mul_assoc _ _⁻¹, inv_mul_cancel₀ guard, mul_one]
  linear_combination
    -(env "a" + env "b" * (env "c" * t)^n)^p * hD -
    (env "d" * t)^m * p * (env "a" + env "b" * (env "c" * t)^n)^(p + -1) * env "b" * hC -
    (env "d" * t)^m * n * (p : 𝕜) * hU

/-- `rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent`, stated through its shared definition. -/
def rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent : CalculusRule := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent.Holds .real := by
  show rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.Holds .real
  exact rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent_holds_complex_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent.Holds .complex := by
  show rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.Holds .complex
  exact rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator : CalculusRule := { rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy with
  id := "integration.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator"
  result := .app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2"))
  integrals := [("I1", Toolkit.twoBinomialPowersWithPMinusOne), ("I2", Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne)]
  conditions := [.gt (.var "p") (.int 0), .eq (.var "c") (.var "d")]
  description := "RUBI 1.1.3.2 #83: split a common-scale binomial even at resonance" }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.body
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ Toolkit.twoBinomialPowersWithPMinusOne Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne (.var "a") (.var "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hp] at h0
  have ep := (I.toInt?_eq _ _).mp hp
  have pos := hcs (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator])
  have hpos : 0 < p := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, ep] using pos)
  have scale := hcs (.eq (.var "c") (.var "d")) (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator])
  simp [Condition.Holds, Defined, eval] at scale
  have pred : I.toInt? (env "p" + -1) = some (p + -1) := (I.toInt?_eq _ _).mpr (by simp [ep])
  have sum : I.toInt? (env "m" + env "n") = some (m+n) :=
    (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hn]; simp)
  norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Defined, eval, hm, hn, hp, scale] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, Toolkit.scaledMonomialPowerTimesScaledBinomialPower, Toolkit.twoBinomialPowersWithPMinusOne, Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hm, hn, hp, pred, sum, scale]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_add_of_defined _ m n (fun h => mul_ne_zero (h0.1 h).1 (h0.1 h).2)
      (fun h => mul_ne_zero (h0.2.1 h).1 (h0.2.1 h).2),
    ← Toolkit.zpow_pred_mul_self _ p hpos.ne' h0.2.2]
  ring

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.Holds .real :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_complex_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.Holds .complex :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.conditions rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.body rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.integrals
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule_pointwise C _ (rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.integrals.head!.2) (rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hom1 : I.toInt? ((-1 : 𝕜) + (km : 𝕜)) = some (-1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : I.toInt? ((km : 𝕜) + (-1 : 𝕜)) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : I.toInt? ((1 : 𝕜) + (km : 𝕜)) = some (1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : I.toInt? ((km : 𝕜) + (1 : 𝕜)) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : I.toInt? ((-2 : 𝕜) + (km : 𝕜)) = some (-2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : I.toInt? ((km : 𝕜) + (-2 : 𝕜)) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : I.toInt? ((2 : 𝕜) + (km : 𝕜)) = some (2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : I.toInt? ((km : 𝕜) + (2 : 𝕜)) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : I.toInt? ((km : 𝕜) - 1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : I.toInt? ((km : 𝕜) - 2) = some (km - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : I.toInt? (env "m" + 1) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : I.toInt? (env "m" + 2) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : I.toInt? (env "m" + -1) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : I.toInt? (env "m" + -2) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hon1 : I.toInt? ((-1 : 𝕜) + (kn : 𝕜)) = some (-1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : I.toInt? ((kn : 𝕜) + (-1 : 𝕜)) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : I.toInt? ((1 : 𝕜) + (kn : 𝕜)) = some (1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : I.toInt? ((kn : 𝕜) + (1 : 𝕜)) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : I.toInt? ((-2 : 𝕜) + (kn : 𝕜)) = some (-2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : I.toInt? ((kn : 𝕜) + (-2 : 𝕜)) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : I.toInt? ((2 : 𝕜) + (kn : 𝕜)) = some (2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : I.toInt? ((kn : 𝕜) + (2 : 𝕜)) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : I.toInt? ((kn : 𝕜) - 1) = some (kn - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : I.toInt? ((kn : 𝕜) - 2) = some (kn - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hop1 : I.toInt? ((-1 : 𝕜) + (kp : 𝕜)) = some (-1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : I.toInt? ((kp : 𝕜) + (-1 : 𝕜)) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : I.toInt? ((1 : 𝕜) + (kp : 𝕜)) = some (1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : I.toInt? ((kp : 𝕜) + (1 : 𝕜)) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : I.toInt? ((-2 : 𝕜) + (kp : 𝕜)) = some (-2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : I.toInt? ((kp : 𝕜) + (-2 : 𝕜)) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : I.toInt? ((2 : 𝕜) + (kp : 𝕜)) = some (2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : I.toInt? ((kp : 𝕜) + (2 : 𝕜)) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : I.toInt? ((kp : 𝕜) - 1) = some (kp - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : I.toInt? ((kp : 𝕜) - 2) = some (kp - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined, eval, hc0, hem, hen, hep, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc0]
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, IsDifferentiable]
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined]
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, hc0, hem, hen, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> simp_all
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, Defined, eval, hm1, hc0, hem, hen, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate, eval, derivativeExpr, hm1, hem, hen, hep, FieldInterpretation.toInt?_cast]
    try field_simp

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.Holds .real := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate.Holds .complex := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy _root_.OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase
  _root_.OSR.Toolkit.scaledMonomialPowerTimesScaledBinomialPower _root_.OSR.Toolkit.twoBinomialPowersWithPMinusOne _root_.OSR.Toolkit.xTimesBinomialPowerTimesReciprocalExponent
  _root_.OSR.Toolkit.aTimesNTimesPOverMPlusOnePlusNTimesP _root_.OSR.Toolkit.reciprocalOfMPlusOnePlusNTimesP _root_.OSR.Toolkit.scaledMonomialPowerMPlusNTimesBinomialPowerPMinusOne _root_.OSR.Toolkit.halfLogarithmOfSquare
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #83: lowering the exponent `p`. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.conditions
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.body
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hs⟩ := hcs
  obtain ⟨hX, hN, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hd := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hc := left_ne_zero_of_mul hN0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((hasDerivAt_id' t).mul ((K.hasDerivAt_const_mul_pow_div hX.self_of_nhds).mul
    (Toolkit.hasDerivAt_binomial_pow_of_scaled_variable K hN.self_of_nhds hA.self_of_nhds))).const_mul (m + 1 + n * p)⁻¹).add
    (h1.const_mul (a * (n * p) * (m + 1 + n * p)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (d * t) m = X, P.pow (a + b * P.pow (c * t) n) p = U
  generalize P.pow (c * t) n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzs : m + 1 + n * p = s at hs ⊢
  field_simp
  rw [← hzs, ← hzA]
  ring

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.HoldsOffAllCuts .real
  exact rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent_holds_complex : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy.HoldsOffAllCuts .complex
  exact rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionLoweringExponentCopy_lowered_exponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #83 at `p = 0`. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.conditions
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.body
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.result := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, hm⟩ := hcs
  have e0 (x : 𝕜) : P.pow x 0 = 1 := by simpa using K.pow_int x 0
  simp only [e0, mul_one] at *
  obtain ⟨hX, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have ht := right_ne_zero_of_mul hX0
  have hd := left_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert ((hasDerivAt_id' t).mul (K.hasDerivAt_const_mul_pow_div hX.self_of_nhds)).const_mul (m + 1)⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  generalize P.pow (d * t) m = X
  field_simp
  ring

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_complex : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #83 with `c = d`: one factor `a + b (c x)^n` is distributed. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.conditions
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.body
      rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.result rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨-, rfl⟩ := hcs
  obtain ⟨hX, hN, hA⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hs (x : 𝕜) (h₁ : P.powDefined (c * x) m) (h₂ : P.powDefined (c * x) n) := by
    simpa using combine _ m n 1 h₁ h₂
  have hXn := (hX.and hN).mono fun x h => (hs x h.1 h.2).1
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul a).add (h2.const_mul b) using 1
  rw [(hs t hX.self_of_nhds hN.self_of_nhds).2, K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow (c * t) n) p = U
  generalize P.pow (c * t) n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_complex : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionSplitNumerator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

/-- #83 at `p = 0`, `m = -1`: the logarithm of `x^2`, which is defined on both half-lines. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  obtain ⟨hp, hm⟩ := hcs
  rw [hp, hm] at hF
  obtain ⟨hX, -⟩ := hF
  have h0 := PowerDerivativeLaws.real.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul h0
  have ht := right_ne_zero_of_mul h0
  have e0 (x : ℝ) : PowerExtension.real.pow x 0 = 1 := by simpa using PowerDerivativeLaws.real.pow_int x 0
  rw [hp, hm]
  simp only [e0, PowerDerivativeLaws.real.pow_neg_one]
  refine ⟨⟨(eventually_ne_nhds ht).mono fun x hx => mul_self_pos.2 hx, Or.inl hd⟩, ?_⟩
  convert (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).log
    (mul_self_ne_zero.2 ht)).const_mul (2⁻¹ * (env "d")⁻¹) using 1
  · funext v; simp only [FieldInterpretation.real, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Over `ℂ` the antiderivative jumps where `x^2` crosses the cut of the logarithm, for example at
`x = i`. -/
theorem rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase_not_holds_complex :
    ¬rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "p" ∨ s = "n" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env]
  have hF : ∀ᶠ v in 𝓝 Complex.I, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase.body := by
    simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    have hne : ∀ᶠ x in 𝓝 Complex.I, x ≠ 0 := eventually_ne_nhds Complex.I_ne_zero
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, -1, by simp⟩, hne.mono fun x hx =>
      Or.inr ⟨hx, 0, by simp⟩, Or.inr ⟨0, by simp⟩⟩
  have hG := (h env hcs Complex.I hF).2
  simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionZeroExponentLogCase, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex] at hG
  exact Section01_01.complex_half_log_sq_not_continuousAt_I (by simpa [Complex.cpow_neg_one] using hG.continuousAt)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.x rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.conditions rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.body rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.result
      rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.integrals rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "v0" "v1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 1) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0) rfl))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.var rfl)
    (by decide))

theorem rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution .real :=
  rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution_holds_complex : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution_holds_real : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_02Rule108XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents
