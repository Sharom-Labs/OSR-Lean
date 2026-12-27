module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsNormalizeExponentialSumsByMagnitude
public import OSR.Rubi.Chapter02.Section02_03.StatedRules101To104WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Normalize an exponential sum by a positive scale without changing its phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

abbrev weightedExponentialSumNormalized (rightBase : Expr) : Expr :=
  let A := exponentialSumLeft
  let B := exponentialSumRight rightBase
  let r := magnitude A
  mul (mul (.fn "u" (.args [v "x"])) (.pow r (v "n")))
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

/-- Normalize the sum by a positive scale, keeping the factor `u(x)` unchanged. -/
def rubi02_03Rule101NormalizeWeightedExponentialSum : CalculusRule := { rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor with
  id := "integration.rubi02_03Rule101NormalizeWeightedExponentialSum"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:82"
  conditions := []
  integrals := [("I1", weightedExponentialSumNormalized (v "F"))] }

def rubi02_03Rule101NormalizeWeightedExponentialSum.heads : List HeadSemantics := []

private theorem rubi02_03Rule101NormalizeWeightedExponentialSum_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (scale : ∀ {r z n}, I.lt 0 r → P.powDefined (r*z) n →
      P.powDefined z n ∧ P.pow (r*z) n = P.pow r n * P.pow z n) :
    let r := rubi02_03Rule101NormalizeWeightedExponentialSum
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule101NormalizeWeightedExponentialSum, rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor, rubi02_03Rule101FunctionTimesExpPowerRewriting, weightedExponentialSumNormalized, exponentialSumLeft, exponentialSumRight,
    base, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨hu, ⟨hA,hB⟩, hZ⟩ := ht
  obtain ⟨h0, hn, hz, he⟩ := normalized_sum_values L S scale (L.alg.ne_zero _ _ hA) hZ
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨hu, ⟨hA, S.absDefined _⟩, hn⟩, ⟨⟨hA, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩, ⟨hB, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩⟩, hz⟩
  · simp only [zero_add, one_mul, mul_assoc, he]

theorem rubi02_03Rule101NormalizeWeightedExponentialSum_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule101NormalizeWeightedExponentialSum.heads rubi02_03Rule101NormalizeWeightedExponentialSum .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule101NormalizeWeightedExponentialSum.heads], fun E _ =>
    rubi02_03Rule101NormalizeWeightedExponentialSum_holds_of_laws (InterpretationLaws.realWithHeads E)
      ⟨MagnitudePowerTransfer.real.absDefined, MagnitudePowerTransfer.real.pos,
        MagnitudePowerTransfer.real.powPos, MagnitudePowerTransfer.real.absMul,
        MagnitudePowerTransfer.real.split, MagnitudePowerTransfer.real.mulPow,
        MagnitudePowerTransfer.real.addPow⟩ (@scale_real)⟩

theorem rubi02_03Rule101NormalizeWeightedExponentialSum_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule101NormalizeWeightedExponentialSum.heads rubi02_03Rule101NormalizeWeightedExponentialSum .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule101NormalizeWeightedExponentialSum.heads], fun E _ =>
    rubi02_03Rule101NormalizeWeightedExponentialSum_holds_of_laws (InterpretationLaws.complexWithHeads E)
      ⟨MagnitudePowerTransfer.complex.absDefined, MagnitudePowerTransfer.complex.pos,
        MagnitudePowerTransfer.complex.powPos, MagnitudePowerTransfer.complex.absMul,
        MagnitudePowerTransfer.complex.split, MagnitudePowerTransfer.complex.mulPow,
        MagnitudePowerTransfer.complex.addPow⟩ (@scale_complex)⟩

/-- Normalize the sum by a positive scale, keeping the factor `u(x)` unchanged. -/
def rubi02_03Rule102NormalizeWeightedExponentialSum : CalculusRule := { rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor with
  id := "integration.rubi02_03Rule102NormalizeWeightedExponentialSum"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:83"
  conditions := []
  integrals := [("I1", weightedExponentialSumNormalized (v "G"))] }

def rubi02_03Rule102NormalizeWeightedExponentialSum.heads : List HeadSemantics := []

private theorem rubi02_03Rule102NormalizeWeightedExponentialSum_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    (scale : ∀ {r z n}, I.lt 0 r → P.powDefined (r*z) n →
      P.powDefined z n ∧ P.pow (r*z) n = P.pow r n * P.pow z n) :
    let r := rubi02_03Rule102NormalizeWeightedExponentialSum
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule102NormalizeWeightedExponentialSum, rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor, rubi02_03Rule102FunctionTimesExpPowerRewriting, weightedExponentialSumNormalized, exponentialSumLeft, exponentialSumRight,
    base, phase, magnitude, mul, add, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨hu, ⟨hA,hB⟩, hZ⟩ := ht
  obtain ⟨h0, hn, hz, he⟩ := normalized_sum_values L S scale (L.alg.ne_zero _ _ hA) hZ
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨hu, ⟨hA, S.absDefined _⟩, hn⟩, ⟨⟨hA, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩, ⟨hB, ⟨⟨hA, S.absDefined _⟩, h0⟩⟩⟩, hz⟩
  · simp only [zero_add, one_mul, mul_assoc, he]

theorem rubi02_03Rule102NormalizeWeightedExponentialSum_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule102NormalizeWeightedExponentialSum.heads rubi02_03Rule102NormalizeWeightedExponentialSum .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule102NormalizeWeightedExponentialSum.heads], fun E _ =>
    rubi02_03Rule102NormalizeWeightedExponentialSum_holds_of_laws (InterpretationLaws.realWithHeads E)
      ⟨MagnitudePowerTransfer.real.absDefined, MagnitudePowerTransfer.real.pos,
        MagnitudePowerTransfer.real.powPos, MagnitudePowerTransfer.real.absMul,
        MagnitudePowerTransfer.real.split, MagnitudePowerTransfer.real.mulPow,
        MagnitudePowerTransfer.real.addPow⟩ (@scale_real)⟩

theorem rubi02_03Rule102NormalizeWeightedExponentialSum_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule102NormalizeWeightedExponentialSum.heads rubi02_03Rule102NormalizeWeightedExponentialSum .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule102NormalizeWeightedExponentialSum.heads], fun E _ =>
    rubi02_03Rule102NormalizeWeightedExponentialSum_holds_of_laws (InterpretationLaws.complexWithHeads E)
      ⟨MagnitudePowerTransfer.complex.absDefined, MagnitudePowerTransfer.complex.pos,
        MagnitudePowerTransfer.complex.powPos, MagnitudePowerTransfer.complex.absMul,
        MagnitudePowerTransfer.complex.split, MagnitudePowerTransfer.complex.mulPow,
        MagnitudePowerTransfer.complex.addPow⟩ (@scale_complex)⟩

end OSR.Rubi
