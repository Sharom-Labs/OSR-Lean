module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules002To025AndVersion4_16Rules008To018
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The literal distinct-root expansion with a nonzero discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem positive_quadratic (v : ℝ) : 0 < 1 + v + v ^ 2 := by
  nlinarith [sq_nonneg (v + 1 / 2)]

/-- The printed formula tested with the unmodified original selectors. -/
def rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion with
    id := rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:27"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads : List HeadSemantics := [Heads.isPolynomial]

/-- The square root of a nonzero constant discriminant is nonzero over `ℂ`. -/
theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted_holds_complex :
    rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads .complex := by
  have hw := rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients_holds_complex
  refine ⟨hw.1, fun E hE => ?_⟩
  have h := (hw.2 E hE).2.2
  refine ⟨by simp [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion], by simp [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion], ?_⟩
  simp only [CalculusRule.HoldsOnDomain, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion,
    rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAnyCoefficients, undefinedOnBranchCutsOf, undefinedAtZerosOf] at h ⊢
  intro env hc
  apply h env
  simp only [List.forall_mem_cons, List.not_mem_nil, and_true,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex,
    Expr.variesWith, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, complex_sqrt_eq_zero] at hc ⊢
  norm_num [Expr.varList, complex_sqrt_eq_zero] at hc ⊢
  tauto

/-- A total constant polynomial is a permitted interpretation of the polynomial metavariable. -/
private noncomputable def constantPolyHead : HeadInterpretation ℝ :=
  {HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem constantPolyHead_admits :
    constantPolyHead.Admits HeadSemantics.real rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads := by
  intro h hh m hm
  simp only [rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads, List.mem_singleton] at hh
  subst h
  simp only [Heads.isPolynomial, Option.some.injEq] at hm
  subst m
  simp [HeadInterpretation.GivesMeaning, constantPolyHead, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning]

/-- A constant polynomial and unit coefficients make the real source regular, but the
first residual requires the real square root of `-3`. -/
theorem rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted.heads .real := by
  intro h
  let r := rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted
  let E := constantPolyHead
  let env : String → ℝ := fun key => if key = "n2" then 2 else 1
  have K := PowerDerivativeLaws.realWithHeads E
  have hr : r.HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) _ _ r.body := h.2 E constantPolyHead_admits
  apply not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_ hr
  · norm_num [r, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion, env,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, E,
      constantPolyHead, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
      Heads.isPolynomialMeaning]
    refine ⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, ⟨1, ?_⟩⟩
    intro v
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, by change (1 : ℝ) = Polynomial.eval v 1; simp⟩
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    have hp1 : (PowerExtension.realWithHeads E).pow v 1 = v := by
      simpa using (K.pow_int v 1)
    have hd1 : (PowerExtension.realWithHeads E).powDefined v 1 := by
      have := K.int_defined v (1 : ℤ)
      simpa [hv.ne'] using this
    have hd2 : (PowerExtension.realWithHeads E).powDefined v 2 := by
      have := K.int_defined v (2 : ℤ)
      simpa [hv.ne'] using this
    norm_num [r, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion, env,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two,
      E, constantPolyHead, hv, hv.ne', hp1, hd1, hd2, (positive_quadratic v).ne']
  · exact List.mem_cons_self ..
  · norm_num [r, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansionAsPrinted, rubi01_02_03_06Rule024XPowerTimesPolynomialOverTrinomialExpansion, env,
      List.head!, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one]

end OSR.Rubi
