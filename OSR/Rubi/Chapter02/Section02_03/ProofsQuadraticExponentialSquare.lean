module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombinationFunctions
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Complete the square in the exponent of a quadratic exponential -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def quadraticExpOffset : Expr :=
  .app2 .mul (.var "v1") (.pow (.app2 .mul (.int 2) (.var "v2")) (.int (-1)))

def quadraticExpCoefficient : Expr :=
  .app1 .exp (.app2 .mul
    (.app2 .add (.var "v0") (.app1 .neg (.app2 .mul (.var "v2") (.pow quadraticExpOffset (.int 2)))))
    (.app1 .ln (.var "F")))

def quadraticExpKernel : Expr :=
  .app1 .exp (.app2 .mul (.app2 .mul (.var "v2") (.pow (.app2 .add (.var "x") quadraticExpOffset) (.int 2)))
    (.app1 .ln (.var "F")))

def quadraticExpConditions : List Condition :=
  [.ne (.var "v2") (.int 0), .defined (.app1 .ln (.var "F"))]

/-- Use a shifted Gaussian kernel, allowing a pure quadratic exponent. -/
def rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare : CalculusRule :=
  { rubi02_03Rule042ExpOfQuadraticUnevaluated with
    id := "integration.rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare"
    result := .app2 .mul quadraticExpCoefficient (.var "I1")
    integrals := [("I1", quadraticExpKernel)]
    description := "Separate the constant exponential and complete the square in the remaining kernel"
    conditions := quadraticExpConditions }

/-- Keep the entire linear power while completing the square in the exponential factor. -/
def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare : CalculusRule :=
  { rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated with
    id := "integration.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare"
    result := .app2 .mul quadraticExpCoefficient (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) quadraticExpKernel)]
    description := "Complete the square in the exponential factor, retaining the linear power"
    conditions := quadraticExpConditions }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem split_quadratic_exponential (L : InverseFunctionLawsNearPoint I P) {F a b c x : 𝕜}
    (hF : I.lnDefined F) (hc : c ≠ 0) (hp : P.powDefined F (a + b*x + c*x^2)) :
    let d := b*(2*c)⁻¹
    I.exp ((a - c*d^2)*I.ln F) * I.exp ((c*(x+d)^2)*I.ln F) = P.pow F (a+b*x+c*x^2) := by
  dsimp only
  rw [L.pow_exp _ _ hp hF, ← L.fn.exp_add]
  congr 1
  field_simp
  ring

private theorem holds_quadratic_exp (L : InverseFunctionLawsNearPoint I P) :
    rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare,
    rubi02_03Rule042ExpOfQuadraticUnevaluated, quadraticExpConditions, quadraticExpCoefficient,
    quadraticExpKernel, quadraticExpOffset] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, ite_false,
    Function.update_self, Function.update_of_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
    Int.cast_ofNat, zpow_neg_one, zpow_ofNat]
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at hF
  obtain ⟨hv, hl⟩ := hc
  have hs := split_quadratic_exponential L hl hv hF
  simp only [sub_eq_add_neg] at hs
  exact ⟨⟨mul_ne_zero two_ne_zero hv, hl⟩, ⟨mul_ne_zero two_ne_zero hv, hl⟩, hs⟩

private theorem holds_weighted_quadratic_exp (L : InverseFunctionLawsNearPoint I P) :
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare,
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated, quadraticExpConditions, quadraticExpCoefficient,
    quadraticExpKernel, quadraticExpOffset] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, ite_false,
    Function.update_self, Function.update_of_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
    Int.cast_ofNat, zpow_neg_one, zpow_ofNat]
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at hF
  obtain ⟨hv, hl⟩ := hc
  have hs := split_quadratic_exponential L hl hv hF.2
  simp only [sub_eq_add_neg] at hs
  refine ⟨⟨hF.1, mul_ne_zero two_ne_zero hv, hl⟩, ⟨mul_ne_zero two_ne_zero hv, hl⟩, ?_⟩
  rw [mul_left_comm, hs]

/-- The rule uses no registered operator heads. -/
noncomputable def rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.heads : List HeadSemantics := []

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare_holds_real :
    rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.HoldsForAllExponentsWithHeads rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.heads], fun E _ => ?_⟩
  exact holds_quadratic_exp (InverseFunctionLawsNearPoint.realWithHeads E)

theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare_holds_complex :
    rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.HoldsForAllExponentsWithHeads rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "v2"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare.heads], fun E _ => ?_⟩
  exact holds_quadratic_exp (InverseFunctionLawsNearPoint.complexWithHeads E)

/-- The rule uses no registered operator heads. -/
noncomputable def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.heads : List HeadSemantics := []

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare_holds_real :
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.HoldsForAllExponentsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.heads], fun E _ => ?_⟩
  exact holds_weighted_quadratic_exp (InverseFunctionLawsNearPoint.realWithHeads E)

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare_holds_complex :
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.HoldsForAllExponentsWithHeads rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "v2"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare.heads], fun E _ => ?_⟩
  exact holds_weighted_quadratic_exp (InverseFunctionLawsNearPoint.complexWithHeads E)

def quadraticExpSample (s : String) : ℝ :=
  if s = "v0" ∨ s = "v1" then 0 else if s = "F" then 2 else 1

/-- The zero intercept and slope give the nonconstant integrand `2^(x²)`, rejected by the old test. -/
theorem rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare_instance :
    let r := rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticExpSample c) ∧
    (∀ x : ℝ, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticExpSample "x" x) r.body) := by
  norm_num [rubi02_03Rule042ExpOfQuadraticUnevaluatedCompletedSquare, rubi02_03Rule042ExpOfQuadraticUnevaluated,
    quadraticExpConditions, quadraticExpSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real]

/-- The weighted sample is `(1+x) 2^(x²)` on the interval `x > -1`. -/
theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare_instance :
    let r := rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quadraticExpSample c) ∧
    (∀ x : ℝ, -1 < x → DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quadraticExpSample "x" x) r.body) := by
  norm_num [rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedCompletedSquare,
    rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated, quadraticExpConditions, quadraticExpSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update]
  exact fun x hx => Or.inl (by linarith)

end OSR.Rubi
