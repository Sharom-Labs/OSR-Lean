module

public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsCoverageByCompletingTheSquare
public import OSR.Toolkit.AffineDegreeDropReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The completed square and the actual affine degree

The nonzero discriminant is still compatible with the vanishing of the
quadratic coefficient in the reciprocal coordinate. The affine case
normalizes by its slope; neither case edits the source integrand.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

open OSR.Toolkit.CompletedSquareReciprocal
open OSR.Toolkit.AffineDegreeDropReciprocal (hasDiscriminant tests normalized lower covers_real)

local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local notation "scaled" => Expr.pow (Expr.var "d" *ₑ Expr.var "x") (Expr.var "m")

private def witness (s : String) : ℝ :=
  if s = "m" then 2 else 1

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, witness, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update,
    hasDiscriminant, AffineDegreeDropReciprocal.discriminant, doubleOrder, a, b, c] $loc)

/-- The written selectors do not add nonzero coefficient tests. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:27"
    conditions := [hasDiscriminant] }

/-- When the leading coefficient vanishes, normalize the affine denominator by its slope. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten with
    id := "integration.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:27"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", scaled *ₑ normalized quarticY)] }

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop_holds_real : rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real scaled quarticY quarticY₂)

/-- A witness for the literal source domain. Every displayed coefficient
is one, so `b²-4ac=-3` and the source denominator is positive on a
positive neighborhood of one. That neighborhood also supplies the
real source power, regardless of the constant root in the residual.
The domain witness is shared by the counterexample and the coverage
statement, rather than relying on the nonempty variant domain. -/
private theorem written_sample : (CoverageReading.real .none).SourceAt rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten, List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst cond; read_chart [witness] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, hv, hv.ne',
      show 0 < 1+v by positivity, show 0 < 1+v^2+v^4 by positivity] at ⊢

/-- On the written range the first residual can take the real square root of −3. -/
theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten_not_holds_real : ¬ rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten) rfl witness 1
    written_sample.1 written_sample.2 (rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansion, List.head!] at ⊢

/-- The genuine completed square and the affine case cover the written source.
For the genuine chart the nonzero quadratic coefficient is enough,
together with the original order relation if the exponent is symbolic.
In the affine chart, the written nonzero discriminant guarantees the
nonzero slope needed for normalization. No witness is used to justify
this implication at arbitrary source points. -/
theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten_covered_by_variants_real :
    rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop] .real :=
  covers_real (by simp [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten]) (by
    intro q h
    simp [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAsWritten] at h ⊢
    exact Or.inl h) rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], written_sample⟩

/-- The written selectors do not add nonzero coefficient tests. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
    conditions := [hasDiscriminant, .ge (.var "m") (.int 2)] }

/-- When the leading coefficient vanishes, normalize the affine denominator by its slope. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop : CalculusRule :=
  { rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten with
    id := "integration.rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", scaled *ₑ normalized quarticY)] }

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop_holds_real : rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real scaled quarticY quarticY₂)

/-- A witness for the literal source domain. Every displayed coefficient
is one, so `b²-4ac=-3` and the source denominator is positive on a
positive neighborhood of one. That neighborhood also supplies the
real source power, regardless of the constant root in the residual.
The domain witness is shared by the counterexample and the coverage
statement, rather than relying on the nonempty variant domain. -/
private theorem written_sample_32 : (CoverageReading.real .none).SourceAt rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_chart [witness] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, hv, hv.ne',
      show 0 < 1+v by positivity, show 0 < 1+v^2+v^4 by positivity] at ⊢

/-- On the written range the first residual can take the real square root of −3. -/
theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten_not_holds_real : ¬ rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten) rfl witness 1
    written_sample_32.1 written_sample_32.2 (rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansion, List.head!] at ⊢

/-- The genuine completed square and the affine case cover the written source.
For the genuine chart the nonzero quadratic coefficient is enough,
together with the original order relation if the exponent is symbolic.
In the affine chart, the written nonzero discriminant guarantees the
nonzero slope needed for normalization. No witness is used to justify
this implication at arbitrary source points. -/
theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten_covered_by_variants_real :
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop] .real :=
  covers_real (by simp [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten]) (by
    intro q h
    simp [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAsWritten] at h ⊢
    exact Or.inl h) rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], written_sample_32⟩

/-- The written selectors do not add nonzero coefficient tests. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
    conditions := [hasDiscriminant] }

/-- When the leading coefficient vanishes, normalize the affine denominator by its slope. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop : CalculusRule :=
  { rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten with
    id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", scaled *ₑ normalized quarticY)] }

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop_holds_real : rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real scaled quarticY quarticY₂)

/-- A witness for the literal source domain. Every displayed coefficient
is one, so `b²-4ac=-3` and the source denominator is positive on a
positive neighborhood of one. That neighborhood also supplies the
real source power, regardless of the constant root in the residual.
The domain witness is shared by the counterexample and the coverage
statement, rather than relying on the nonempty variant domain. -/
private theorem written_sample_33 : (CoverageReading.real .none).SourceAt rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten, List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst cond; read_chart [witness] at ⊢
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, hv, hv.ne',
      show 0 < 1+v by positivity, show 0 < 1+v^2+v^4 by positivity] at ⊢

/-- On the written range the first residual can take the real square root of −3. -/
theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten_not_holds_real : ¬ rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten) rfl witness 1
    written_sample_33.1 written_sample_33.2 (rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansion, List.head!] at ⊢

/-- The genuine completed square and the affine case cover the written source.
For the genuine chart the nonzero quadratic coefficient is enough,
together with the original order relation if the exponent is symbolic.
In the affine chart, the written nonzero discriminant guarantees the
nonzero slope needed for normalization. No witness is used to justify
this implication at arbitrary source points. -/
theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten_covered_by_variants_real :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByAffineDegreeDrop] .real :=
  covers_real (by simp [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten]) (by
    intro q h
    simp [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAsWritten] at h ⊢
    exact Or.inl h) rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], written_sample_33⟩

end OSR.Rubi
