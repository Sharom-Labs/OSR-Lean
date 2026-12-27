module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Normalize binomial powers under inverse-tangent exponential weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace NormalizeArctangentMagnitude
abbrev x := v "x"
abbrev p := v "p"
abbrev u := Expr.fn "u" (.args [x])
abbrev magPow (z : Expr) := Expr.pow (magnitude z) p
abbrev phasePow (z : Expr) := Expr.pow (phase z) p
abbrev weight (reciprocal : Bool) := Expr.app1 .exp
  (mul (v "n") (.app1 .arctan (if reciprocal then inv (mul (v "a") x) else mul (v "a") x)))
abbrev quadratic := base "c" "d" (sqExpr x)
abbrev normalizedQuadratic := add (.int 1) (mul (sqExpr (v "a")) (sqExpr x))
abbrev linear := base "c" "d" x
abbrev normalizedLinear := add (.int 1) (mul (v "c") (inv (mul (v "d") x)))

private theorem factor_magnitude {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P)
    {z a b p : 𝕜} (he : z = a * b) (hz : P.powDefined z p) :
    I.fn .abs z ≠ 0 ∧ P.powDefined (z * (I.fn .abs z)⁻¹) p ∧
    P.powDefined (I.fn .abs a) p ∧ P.powDefined (I.fn .abs b) p ∧
    P.pow (I.fn .abs a) p * (P.pow (z * (I.fn .abs z)⁻¹) p * P.pow (I.fn .abs b) p) = P.pow z p := by
  have hz0 := L.pow.ne_zero _ _ hz
  have ha := S.pos (left_ne_zero_of_mul (he ▸ hz0))
  have hb := S.pos (right_ne_zero_of_mul (he ▸ hz0))
  obtain ⟨hp, hsplit⟩ := S.split hz
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) (S.pos hz0)), hp, S.powPos ha, S.powPos hb, ?_⟩
  calc
    _ = P.pow (z * (I.fn .abs z)⁻¹) p * (P.pow (I.fn .abs a) p * P.pow (I.fn .abs b) p) := by ring
    _ = P.pow z p := by rw [← S.mulPow ha hb, ← S.absMul, ← he, hsplit]

private theorem real_magnitude (E : HeadInterpretation ℝ) :
    Laws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  absDefined := MagnitudePowerTransfer.real.absDefined
  pos := MagnitudePowerTransfer.real.pos
  powPos := MagnitudePowerTransfer.real.powPos
  absMul := MagnitudePowerTransfer.real.absMul
  split := MagnitudePowerTransfer.real.split
  mulPow := MagnitudePowerTransfer.real.mulPow
  addPow := MagnitudePowerTransfer.real.addPow

private theorem complex_magnitude (E : HeadInterpretation ℂ) :
    Laws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  absDefined := MagnitudePowerTransfer.complex.absDefined
  pos := MagnitudePowerTransfer.complex.pos
  powPos := MagnitudePowerTransfer.complex.powPos
  absMul := MagnitudePowerTransfer.complex.absMul
  split := MagnitudePowerTransfer.complex.split
  mulPow := MagnitudePowerTransfer.complex.mulPow
  addPow := MagnitudePowerTransfer.complex.addPow

end NormalizeArctangentMagnitude
open NormalizeArctangentMagnitude

/-- Normalize the magnitude but retain the phase of the original power. -/
def rubi05_03_06Rule031NormalizePowerByMagnitude : CalculusRule where
  id := "integration.rubi05_03_06Rule031NormalizePowerByMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:30"
  shape := .antiderivRec; x := "x"
  body := rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.body
  result := mul (magPow (v "c")) (v "I1")
  integrals := [("I1", mul (mul u (mul (phasePow quadratic) (magPow normalizedQuadratic))) (weight false))]
  independent := rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.independent
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))]
  priority := rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.priority
  description := "RUBI 5.3.6 #30: normalize the magnitude without splitting the phase"
  provenance := rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.provenance

/-- The only unknown head is the arbitrary integrand factor. -/
noncomputable def rubi05_03_06Rule031NormalizePowerByMagnitude.heads : List HeadSemantics := []

private theorem rubi05_03_06Rule031NormalizePowerByMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi05_03_06Rule031NormalizePowerByMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule031NormalizePowerByMagnitude, rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, magPow, phasePow, quadratic, normalizedQuadratic, linear, normalizedLinear,
    weight, u, p, x, phase, magnitude, base, inv, sqExpr, ite_true, ite_false, Bool.false_eq_true] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hz⟩, ha⟩ := ht
  have he : env "c" + env "d" * t ^ 2 = env "c" * (1 + env "a" ^ 2 * t ^ 2) := by rw [hc]; ring
  obtain ⟨habs, hp, hc', hn, hval⟩ := factor_magnitude L S he hz
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "c")) (env "p"), 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hu, ⟨⟨S.absDefined _, habs⟩, hp⟩, S.absDefined _, hn⟩, ha⟩, ⟨S.absDefined _, hc'⟩, ?_⟩
  linear_combination I.ext.fn "u" [t] * I.exp (env "n" * I.arctan (env "a" * t)) * hval

theorem rubi05_03_06Rule031NormalizePowerByMagnitude_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule031NormalizePowerByMagnitude.heads rubi05_03_06Rule031NormalizePowerByMagnitude .real :=
  ⟨by simp [rubi05_03_06Rule031NormalizePowerByMagnitude.heads, AllHeadsHaveMeaning], fun E _ =>
    rubi05_03_06Rule031NormalizePowerByMagnitude_holds_of_laws (InterpretationLaws.realWithHeads E) (real_magnitude E)⟩

theorem rubi05_03_06Rule031NormalizePowerByMagnitude_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule031NormalizePowerByMagnitude.heads rubi05_03_06Rule031NormalizePowerByMagnitude .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi05_03_06Rule031NormalizePowerByMagnitude.heads, AllHeadsHaveMeaning], fun E _ =>
    rubi05_03_06Rule031NormalizePowerByMagnitude_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_magnitude E)⟩

/-- Normalize the magnitude but retain the phase of the original power. -/
def rubi05_03_06Rule050NormalizePowerByMagnitude : CalculusRule where
  id := "integration.rubi05_03_06Rule050NormalizePowerByMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:48"
  shape := .antiderivRec; x := "x"
  body := rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.body
  result := mul (magPow (v "d")) (v "I1")
  integrals := [("I1", mul (mul u (mul (phasePow linear) (mul (magPow x) (magPow normalizedLinear)))) (weight true))]
  independent := rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.independent
  conditions := [.ne (.var "d") (.int 0)]
  priority := rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.priority
  description := "RUBI 5.3.6 #48: normalize the magnitude without splitting the phase"
  provenance := rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.provenance

/-- The only unknown head is the arbitrary integrand factor. -/
noncomputable def rubi05_03_06Rule050NormalizePowerByMagnitude.heads : List HeadSemantics := []

private theorem rubi05_03_06Rule050NormalizePowerByMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi05_03_06Rule050NormalizePowerByMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule050NormalizePowerByMagnitude, rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting, magPow, phasePow, quadratic, normalizedQuadratic, linear, normalizedLinear,
    weight, u, p, x, phase, magnitude, base, inv, sqExpr, ite_true, ite_false, Bool.false_eq_true] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hz⟩, ha⟩ := ht
  have ht0 := right_ne_zero_of_mul ha.1
  have hdt := mul_ne_zero hc ht0
  let w := 1 + env "c" * (env "d" * t)⁻¹
  have he : env "c" + env "d" * t = env "d" * (t * w) := by
    dsimp [w]
    field_simp
    ring
  obtain ⟨habs, hp, hd, _, hval⟩ := factor_magnitude L S he hz
  have hw : w ≠ 0 := fun h => L.pow.ne_zero _ _ hz (by simp [he, h])
  have ht' := S.pos ht0
  have hw' := S.pos hw
  rw [S.absMul, S.mulPow ht' hw'] at hval
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "d")) (env "p"), 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hu, ⟨⟨S.absDefined _, habs⟩, hp⟩, ⟨S.absDefined _, S.powPos ht'⟩,
      ⟨hdt, S.absDefined _⟩, S.powPos hw'⟩, ha⟩, ⟨S.absDefined _, hd⟩, ?_⟩
  change _ + _ * (_ * (_ * (_ * P.pow (I.fn .abs w) (env "p"))) * _) = _
  linear_combination I.ext.fn "u" [t] * I.exp (env "n" * I.arctan (env "a" * t)⁻¹) * hval

theorem rubi05_03_06Rule050NormalizePowerByMagnitude_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule050NormalizePowerByMagnitude.heads rubi05_03_06Rule050NormalizePowerByMagnitude .real :=
  ⟨by simp [rubi05_03_06Rule050NormalizePowerByMagnitude.heads, AllHeadsHaveMeaning], fun E _ =>
    rubi05_03_06Rule050NormalizePowerByMagnitude_holds_of_laws (InterpretationLaws.realWithHeads E) (real_magnitude E)⟩

theorem rubi05_03_06Rule050NormalizePowerByMagnitude_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule050NormalizePowerByMagnitude.heads rubi05_03_06Rule050NormalizePowerByMagnitude .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi05_03_06Rule050NormalizePowerByMagnitude.heads, AllHeadsHaveMeaning], fun E _ =>
    rubi05_03_06Rule050NormalizePowerByMagnitude_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_magnitude E)⟩


example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun k => if k = "p" then 1/3 else if k = "c" ∨ k = "x" then 1 else 0
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi05_03_06Rule031NormalizePowerByMagnitude.conditions ∧ TermIsDefined I P env rubi05_03_06Rule031NormalizePowerByMagnitude.body := by
  norm_num [rubi05_03_06Rule031NormalizePowerByMagnitude, rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "p" then 1/3 else if k = "c" ∨ k = "x" then 1 else 0
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi05_03_06Rule031NormalizePowerByMagnitude.conditions ∧ TermIsDefined I P env rubi05_03_06Rule031NormalizePowerByMagnitude.body := by
  norm_num [rubi05_03_06Rule031NormalizePowerByMagnitude, rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]

example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "d" then -2 else if k = "c" then 3 else if k = "a" ∨ k = "x" then 1 else 0
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi05_03_06Rule050NormalizePowerByMagnitude.conditions ∧ TermIsDefined I P env rubi05_03_06Rule050NormalizePowerByMagnitude.body := by
  norm_num [rubi05_03_06Rule050NormalizePowerByMagnitude, rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "d" then -2 else if k = "c" then 3 else if k = "a" ∨ k = "x" then 1 else 0
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi05_03_06Rule050NormalizePowerByMagnitude.conditions ∧ TermIsDefined I P env rubi05_03_06Rule050NormalizePowerByMagnitude.body := by
  norm_num [rubi05_03_06Rule050NormalizePowerByMagnitude, rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
