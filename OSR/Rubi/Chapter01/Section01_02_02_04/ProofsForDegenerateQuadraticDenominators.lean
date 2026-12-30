module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
public import OSR.Toolkit.ConstantAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Charts at a degenerate quadratic denominator in the 4.16.1 quartic rules

These variants preserve the body, independence list and locator of the
written source. They pull a constant reciprocal out of the integrand;
with zero intercept, the remaining `x⁻²` is kept as an explicit factor.
-/

/-! # Extract the coefficient from a degenerate quadratic denominator

The numerator stays arbitrary. At zero intercept, keep the reciprocal of
`x²` in the residual instead of moving the shift into another principal
power. At zero quadratic coefficient, pull out the constant denominator.
-/

namespace OSR.Toolkit.QuadraticDenominatorDegeneracies

open OSR.Calculus OSR.FractionalPower
open OSR.Toolkit.StationaryDenominator (mul inv)

abbrev x : Expr := .var "x"
abbrev d : Expr := .var "d"
abbrev e : Expr := .var "e"
abbrev xSquared : Expr := .pow x (.int 2)
abbrev den : Expr := .app2 .add d (mul e xSquared)
abbrev source (N : Expr) : Expr := mul N (inv den)
abbrev coefficient (zeroIntercept : Bool) : Expr := if zeroIntercept then e else d
abbrev guards (zeroIntercept : Bool) : List Condition :=
  [.eq (if zeroIntercept then d else e) (.int 0)]
abbrev result (zeroIntercept : Bool) : Expr := mul (inv (coefficient zeroIntercept)) (.var "I1")
abbrev remainder (zeroIntercept : Bool) (N : Expr) : Expr :=
  if zeroIntercept then mul N (inv xSquared) else N
abbrev residuals (zeroIntercept : Bool) (N : Expr) : List (String × Expr) :=
  [("I1", remainder zeroIntercept N)]

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem no_quad (L : InterpretationLaws I P) (N : Expr) :
    ReductionHoldsForAllExponents I P "x" (guards false) (source N) (result false) (residuals false N) := by
  refine StationaryDenominator.pull_inverse L ?_ (by decide)
  constructor
  · intro env hc t _
    have he : env "e" = 0 := by
      simpa [guards, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
    simp [coefficient, den, StationaryDenominator.mul, TermIsDefined, exprValue, Function.update, he]
  · intro env _ t
    rfl

private theorem no_intercept (L : InterpretationLaws I P) (N : Expr) :
    ReductionHoldsForAllExponents I P "x" (guards true) (source N) (result true) (residuals true N) := by
  refine L.reductionHolds_of_linear_combination (by
    change isLinearInIntegrals "x" ["I1"] (result true) = true
    decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  have hd : env "d" = 0 := by
    simpa [guards, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  have hf : TermIsDefined I P ρ N ∧ env "e" * t ^ 2 ≠ 0 := by
    simpa [source, den, StationaryDenominator.mul, inv, TermIsDefined, exprValue,
      Function.update, ρ, hd] using hF
  obtain ⟨hdN, hPole⟩ := hf
  have he := left_ne_zero_of_mul hPole
  have htSq := right_ne_zero_of_mul hPole
  refine ⟨?_, ?_, ?_⟩
  · simpa [residuals, remainder, AllIntegrandsDefined, StationaryDenominator.mul, inv,
      TermIsDefined, exprValue, Function.update, ρ] using And.intro hdN htSq
  · simp [result, coefficient, residuals, assignmentWithIntegrals, StationaryDenominator.mul,
      inv, TermIsDefined, exprValue, he]
  · simp [source, den, residuals, remainder, result, coefficient, assignmentWithIntegrals,
      StationaryDenominator.mul, inv, exprValue, Function.update, ρ, hd, mul_inv_rev,
      mul_assoc, mul_left_comm, mul_comm]

/-- Neither branch inserts a restriction into the numerator or the written input. -/
theorem holds (L : InterpretationLaws I P) (zeroIntercept : Bool) (N : Expr) :
    ReductionHoldsForAllExponents I P "x" (guards zeroIntercept) (source N)
      (result zeroIntercept) (residuals zeroIntercept N) := by
  cases zeroIntercept
  · exact no_quad L N
  · exact no_intercept L N

end OSR.Toolkit.QuadraticDenominatorDegeneracies

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.QuadraticDenominatorDegeneracies

abbrev degenerateQuartic (trinomial : Bool) : Expr :=
  let constant := Expr.var "a"
  let linear := .app2 .mul (.var "b") (.pow x (.int 2))
  let leading := .app2 .mul (.var "c") (.pow x (.int 4))
  .app2 .add (if trinomial then .app2 .add constant linear else constant) leading

abbrev degenerateQuarticNumerator (trinomial : Bool) : Expr := .app2 .mul
  (.pow (.app2 .mul (.var "f") x) (.var "m")) (.pow (degenerateQuartic trinomial) (.var "p"))

abbrev degenerateQuarticDiscriminant : Condition := .ne (.app2 .add (.pow (.var "b") (.int 2))
  (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)

/-- Keep the written result and its legacy identifier; restore the catalogue selectors. -/
def quarticSourceWithSelectors (r : CalculusRule) (suffix : String) (conditions : List Condition) : CalculusRule :=
  { r with id := r.id ++ suffix, conditions := conditions }

/-- Restore the selectors without treating degree or scale assumptions as written tests. -/
def rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [degenerateQuarticDiscriminant, .gt (.var "p") (.int 0), .gt (.int (-2)) (.var "m")] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55" }

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := result true
    integrals := residuals true (degenerateQuarticNumerator true)
    conditions := guards true }

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real true (degenerateQuarticNumerator true))

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex true (degenerateQuarticNumerator true))

/-- Restore the selectors without treating degree or scale assumptions as written tests. -/
def rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.gt (.var "p") (.int 0), .gt (.int (-2)) (.var "m")] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56" }

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := result true
    integrals := residuals true (degenerateQuarticNumerator false)
    conditions := guards true }

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real true (degenerateQuarticNumerator false))

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex true (degenerateQuarticNumerator false))

/-- Restore the selectors without treating degree or scale assumptions as written tests. -/
def rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [degenerateQuarticDiscriminant, .gt (.var "p") (.int 0), .gt (.int 0) (.var "m")] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57" }

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := result true
    integrals := residuals true (degenerateQuarticNumerator true)
    conditions := guards true }

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real true (degenerateQuarticNumerator true))

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex true (degenerateQuarticNumerator true))

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantDenominator"
    result := result false
    integrals := residuals false (degenerateQuarticNumerator true)
    conditions := guards false }

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator_holds_real :
    rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real false (degenerateQuarticNumerator true))

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator_holds_complex :
    rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex false (degenerateQuarticNumerator true))

/-- Restore the selectors without treating degree or scale assumptions as written tests. -/
def rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.gt (.var "p") (.int 0), .gt (.int 0) (.var "m")] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58" }

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := result true
    integrals := residuals true (degenerateQuarticNumerator false)
    conditions := guards true }

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real true (degenerateQuarticNumerator false))

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex true (degenerateQuarticNumerator false))

/-- Pull the surviving coefficient outside the integral on this denominator chart. -/
def rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantDenominator"
    result := result false
    integrals := residuals false (degenerateQuarticNumerator false)
    conditions := guards false }

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator_holds_real :
    rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds InterpretationLaws.real false (degenerateQuarticNumerator false))

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator_holds_complex :
    rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex false (degenerateQuarticNumerator false))

end OSR.Rubi
