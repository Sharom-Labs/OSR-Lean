module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRule030
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine the magnitudes of powers of reciprocal trigonometric functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

abbrev reciprocalTrigAngle : Expr := add (v "e") (mul (v "f") (v "x"))
abbrev scaledSine : Expr := mul (v "a") (.app1 .sin reciprocalTrigAngle)
abbrev scaledCosecant : Expr := mul (v "b") (.app1 .csc reciprocalTrigAngle)

/-- Combine only the positive magnitudes, keeping the powers of the two phases separate. -/
def rubi04_01_00_01Rule030CombineReciprocalMagnitudes : CalculusRule :=
  { rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting with
    id := "integration.rubi04_01_00_01Rule030CombineReciprocalMagnitudes"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:24"
    result := mul (.pow (magnitude (mul (v "a") (v "b"))) (v "n")) (v "I1")
    integrals := [("I1", mul (mul (.pow (phase scaledSine) (v "m")) (.pow (phase scaledCosecant) (v "n")))
      (.pow (magnitude scaledSine) (add (v "m") (mul (.int (-1)) (v "n")))))]
    conditions := [] }

private theorem reciprocal_magnitude_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) {u w g m n : 𝕜}
    (he : u*w = g) (hu : P.powDefined u m) (hw : P.powDefined w n) :
    let U := I.fn .abs u; let W := I.fn .abs w; let G := I.fn .abs g
    U ≠ 0 ∧ W ≠ 0 ∧ P.powDefined (u*U⁻¹) m ∧ P.powDefined (w*W⁻¹) n ∧
      P.powDefined U (m + -1*n) ∧ P.powDefined G n ∧
      P.pow G n * ((P.pow (u*U⁻¹) m * P.pow (w*W⁻¹) n) * P.pow U (m + -1*n)) = P.pow u m * P.pow w n := by
  dsimp only
  have hU := S.pos (L.pow.ne_zero _ _ hu)
  have hW := S.pos (L.pow.ne_zero _ _ hw)
  obtain ⟨du, eu⟩ := S.split hu
  obtain ⟨dw, ew⟩ := S.split hw
  have hg := S.powPos (p := n) (S.pos (he ▸ mul_ne_zero (L.pow.ne_zero _ _ hu) (L.pow.ne_zero _ _ hw)))
  obtain ⟨hd, ed⟩ := L.pow_eq_pow_mul_pow_sub (S.powPos (p := n) hU) (S.powPos (p := m) hU)
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := m) hU), L.pow.ne_zero _ _ (S.powPos (p := n) hW), du, dw, hd, hg, ?_⟩
  rw [← he, S.absMul, S.mulPow hU hW, ← eu, ← ew, ed]
  ring

private theorem combine_reciprocal_magnitudes_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi04_01_00_01Rule030CombineReciprocalMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi04_01_00_01Rule030CombineReciprocalMagnitudes, rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting,
    reciprocalTrigAngle, scaledSine, scaledCosecant, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hu, hc, hw⟩ := ht
  let z := env "e" + env "f" * t
  have hs := L.fn.csc_ne z hc
  have he : (env "a" * I.sin z) * (env "b" * I.fn .csc z) = env "a" * env "b" := by
    rw [L.fn.csc_eq]
    field_simp
  obtain ⟨u0, w0, du, dw, dh, dg, hv⟩ := reciprocal_magnitude_values L S he hu hw
  exact ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "a" * env "b")) (env "n"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨⟨S.absDefined _, u0⟩, du⟩, ⟨⟨hc, ⟨⟨hc, S.absDefined _⟩, w0⟩⟩, dw⟩⟩,
      ⟨S.absDefined _, .inr dh⟩⟩, ⟨S.absDefined _, dg⟩, by rw [zero_add, hv]⟩

theorem rubi04_01_00_01Rule030CombineReciprocalMagnitudes_holds_real :
    rubi04_01_00_01Rule030CombineReciprocalMagnitudes.HoldsForAllExponents .real :=
  combine_reciprocal_magnitudes_holds InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi04_01_00_01Rule030CombineReciprocalMagnitudes_holds_complex :
    rubi04_01_00_01Rule030CombineReciprocalMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  combine_reciprocal_magnitudes_holds InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "e" then Real.pi / 2
      else if k = "a" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_00_01Rule030CombineReciprocalMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi04_01_00_01Rule030CombineReciprocalMagnitudes.body := by
  norm_num [rubi04_01_00_01Rule030CombineReciprocalMagnitudes, rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting,
    AllConditionsHold, TermIsDefined, evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.mem_slitPlane_iff,
    RealFunctions.csc, ComplexFunctions.csc]
  exact ⟨1, by norm_num⟩

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "e" then (Real.pi : ℂ) / 2
      else if k = "a" then -1 else if k = "n" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_00_01Rule030CombineReciprocalMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_00_01Rule030CombineReciprocalMagnitudes.body := by
  norm_num [rubi04_01_00_01Rule030CombineReciprocalMagnitudes, rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting,
    AllConditionsHold, TermIsDefined, evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Real.sin_pi_div_two, Complex.sin_pi_div_two, Complex.mem_slitPlane_iff,
    RealFunctions.csc, ComplexFunctions.csc]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
