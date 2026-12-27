module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Normalize an exponential sum by a positive scale without changing its phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

abbrev exponentialSumLeft : Expr := .pow (v "F") (base "v0" "v1" (v "x"))
abbrev exponentialSumRight (rightBase : Expr) : Expr := .pow rightBase (base "w0" "w1" (v "x"))
abbrev exponentialSumNormalized (rightBase : Expr) : Expr :=
  let A := exponentialSumLeft
  let B := exponentialSumRight rightBase
  let r := magnitude A
  mul (mul (v "u") (.pow r (v "n")))
    (.pow (add (mul (v "a") (phase A)) (mul (v "b") (mul B (inv r)))) (v "n"))

private theorem normalized_sum_values {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (scale : ∀ {r z n}, I.lt 0 r → P.powDefined (r*z) n →
      P.powDefined z n ∧ P.pow (r*z) n = P.pow r n * P.pow z n)
    {A B a b n : 𝕜} (hA : A ≠ 0) (hZ : P.powDefined (a*A+b*B) n) :
    let r := I.fn .abs A
    let z := a*(A*r⁻¹)+b*(B*r⁻¹)
    r ≠ 0 ∧ P.powDefined r n ∧ P.powDefined z n ∧ P.pow r n * P.pow z n = P.pow (a*A+b*B) n := by
  dsimp only
  have hp := S.pos hA
  have hr := S.powPos (p := n) hp
  have hr0 := L.pow.ne_zero _ _ hr
  have hnorm : I.fn .abs A * (a*(A*(I.fn .abs A)⁻¹)+b*(B*(I.fn .abs A)⁻¹)) = a*A+b*B := by
    field_simp
  obtain ⟨hd, he⟩ := scale hp (hnorm ▸ hZ)
  rw [hnorm] at he
  exact ⟨hr0, hr, hd, he.symm⟩

private theorem scale_real {r z n : ℝ} (hr : FieldInterpretation.real.lt 0 r)
    (h : PowerExtension.real.powDefined (r*z) n) :
    PowerExtension.real.powDefined z n ∧ (r*z)^n = r^n*z^n := by
  obtain ⟨hd, he, _⟩ := rpow_mul_pos_left hr h
  exact ⟨hd, he⟩

private theorem scale_complex {r z n : ℂ} (hr : FieldInterpretation.complex.lt 0 r)
    (h : PowerExtension.complex.powDefined (r*z) n) :
    PowerExtension.complex.powDefined z n ∧ (r*z)^n = r^n*z^n := by
  have hd := (OSR.FractionalPower.PositiveFactor.complexWithHeads (.none : HeadInterpretation ℂ)).cancel r z n hr h
  have hz := InterpretationLaws.complex.pow.ne_zero _ _ hd
  have hr0 := left_ne_zero_of_mul (InterpretationLaws.complex.pow.ne_zero _ _ h)
  obtain ⟨t, ht, rfl⟩ := exists_real_of_pos hr
  refine ⟨hd, ?_⟩
  rw [mul_comm (t : ℂ) z, Complex.cpow_def_of_ne_zero (mul_ne_zero hz hr0),
    Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hr0,
    Complex.log_mul_ofReal t ht z hz, ← Complex.ofReal_log ht.le, ← Complex.exp_add]
  congr 1
  ring

/-- Normalize by the magnitude of the first exponential, not the exponential itself. -/
def rubi02_03Rule103NormalizeExponentialSum : CalculusRule where
  id := "integration.rubi02_03Rule103NormalizeExponentialSum"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:84"
  shape := .antiderivRec; x := "x"
  body := rubi02_03Rule103FunctionTimesExpPowerRewriting.body
  result := v "I1"
  integrals := [("I1", exponentialSumNormalized (v "F"))]
  independent := rubi02_03Rule103FunctionTimesExpPowerRewriting.independent
  conditions := []
  priority := rubi02_03Rule103FunctionTimesExpPowerRewriting.priority
  description := "RUBI 2.3 #84: normalize the exponential sum by a positive scale"
  provenance := rubi02_03Rule103FunctionTimesExpPowerRewriting.provenance

private theorem rubi02_03Rule103NormalizeExponentialSum_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (scale : ∀ {r z n}, I.lt 0 r → P.powDefined (r*z) n →
      P.powDefined z n ∧ P.pow (r*z) n = P.pow r n * P.pow z n) :
    let r := rubi02_03Rule103NormalizeExponentialSum
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule103NormalizeExponentialSum, rubi02_03Rule103FunctionTimesExpPowerRewriting, exponentialSumNormalized, exponentialSumLeft, exponentialSumRight,
    base, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨⟨hA,hB⟩, hZ⟩ := ht
  obtain ⟨h0, hn, hz, he⟩ := normalized_sum_values L S scale (L.alg.ne_zero _ _ hA) hZ
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨⟨hA, S.absDefined _⟩, hn⟩, ⟨⟨hA, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩, ⟨hB, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩⟩, hz⟩
  · simp only [zero_add, one_mul, mul_assoc, he]

theorem rubi02_03Rule103NormalizeExponentialSum_holds_real : rubi02_03Rule103NormalizeExponentialSum.HoldsForAllExponents .real :=
  rubi02_03Rule103NormalizeExponentialSum_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real scale_real

theorem rubi02_03Rule103NormalizeExponentialSum_holds_complex : rubi02_03Rule103NormalizeExponentialSum.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) <|
  rubi02_03Rule103NormalizeExponentialSum_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex scale_complex

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi02_03Rule103NormalizeExponentialSum.conditions ∧
    TermIsDefined .real .real env rubi02_03Rule103NormalizeExponentialSum.body := by
  norm_num [rubi02_03Rule103NormalizeExponentialSum, rubi02_03Rule103FunctionTimesExpPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_03Rule103NormalizeExponentialSum.conditions ∧
    TermIsDefined .complex .complex env rubi02_03Rule103NormalizeExponentialSum.body := by
  norm_num [rubi02_03Rule103NormalizeExponentialSum, rubi02_03Rule103FunctionTimesExpPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Normalize by the magnitude of the first exponential, not the exponential itself. -/
def rubi02_03Rule104NormalizeExponentialSum : CalculusRule where
  id := "integration.rubi02_03Rule104NormalizeExponentialSum"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:85"
  shape := .antiderivRec; x := "x"
  body := rubi02_03Rule104FunctionTimesExpPowerRewriting.body
  result := v "I1"
  integrals := [("I1", exponentialSumNormalized (v "G"))]
  independent := rubi02_03Rule104FunctionTimesExpPowerRewriting.independent
  conditions := []
  priority := rubi02_03Rule104FunctionTimesExpPowerRewriting.priority
  description := "RUBI 2.3 #85: normalize the exponential sum by a positive scale"
  provenance := rubi02_03Rule104FunctionTimesExpPowerRewriting.provenance

private theorem rubi02_03Rule104NormalizeExponentialSum_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (scale : ∀ {r z n}, I.lt 0 r → P.powDefined (r*z) n →
      P.powDefined z n ∧ P.pow (r*z) n = P.pow r n * P.pow z n) :
    let r := rubi02_03Rule104NormalizeExponentialSum
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule104NormalizeExponentialSum, rubi02_03Rule104FunctionTimesExpPowerRewriting, exponentialSumNormalized, exponentialSumLeft, exponentialSumRight,
    base, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨⟨hA,hB⟩, hZ⟩ := ht
  obtain ⟨h0, hn, hz, he⟩ := normalized_sum_values L S scale (L.alg.ne_zero _ _ hA) hZ
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨⟨hA, S.absDefined _⟩, hn⟩, ⟨⟨hA, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩, ⟨hB, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩⟩, hz⟩
  · simp only [zero_add, one_mul, mul_assoc, he]

theorem rubi02_03Rule104NormalizeExponentialSum_holds_real : rubi02_03Rule104NormalizeExponentialSum.HoldsForAllExponents .real :=
  rubi02_03Rule104NormalizeExponentialSum_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real scale_real

theorem rubi02_03Rule104NormalizeExponentialSum_holds_complex : rubi02_03Rule104NormalizeExponentialSum.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) <|
  rubi02_03Rule104NormalizeExponentialSum_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex scale_complex

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi02_03Rule104NormalizeExponentialSum.conditions ∧
    TermIsDefined .real .real env rubi02_03Rule104NormalizeExponentialSum.body := by
  norm_num [rubi02_03Rule104NormalizeExponentialSum, rubi02_03Rule104FunctionTimesExpPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_03Rule104NormalizeExponentialSum.conditions ∧
    TermIsDefined .complex .complex env rubi02_03Rule104NormalizeExponentialSum.body := by
  norm_num [rubi02_03Rule104NormalizeExponentialSum, rubi02_03Rule104FunctionTimesExpPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
