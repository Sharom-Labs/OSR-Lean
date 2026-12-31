module

public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.ReciprocalQuarticDegreeReduction
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A quartic-factorization divisor can fail at a quadratic specialization -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.ReciprocalQuarticDegreeReduction

abbrev reciprocalQuarticDiscriminant := add (.pow b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev reciprocalQuarticDiscriminantTest := Condition.ne reciprocalQuarticDiscriminant (z 0)
abbrev reciprocalQuarticWrittenTests (lo hi : ℤ) : List Condition :=
  [reciprocalQuarticDiscriminantTest, .ge m (z lo), .gt (z hi) m, .gt (z 0) reciprocalQuarticDiscriminant]

private def witness (order : ℂ) (s : String) : ℂ :=
  if s = "m" then order else if s = "c" then 0 else if s = "b" then Complex.I else 1

private theorem sample : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧ 1 + Complex.I * t^2 ≠ 0 := by
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))
  have hq : ContinuousAt (fun t : ℂ => 1 + Complex.I * t^2) 1 := by fun_prop
  exact ht.and (hq.eventually_ne (by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr))

local macro "read_degree" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [witness, $ts,*, CoverageReading.complex, CoverageReading.SourceAt, CoverageReading.AppliesAt,
    HasValueOffCuts, ConditionHoldsWithPrincipalValues, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads,
    PrincipalDomain.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Function.update, assignmentWithIntegralValues, List.lookup, List.head!,
    Complex.cpow_neg_one, Complex.cpow_natCast, Complex.I_sq, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    reciprocalQuarticDiscriminantTest, reciprocalQuarticDiscriminant, tests, v, z, a, b, c, m, x, mul, add] $loc)

private theorem covers {r : CalculusRule} {qId uId : String} {order : ℂ}
    (hc : reciprocalQuarticDiscriminantTest ∈ r.conditions)
    (hh : r.residualIntegralHoles = ["I1", "I2"])
    (h0 : r.excluded = [] ∧ r.offCutComplex = [])
    (hw : (CoverageReading.complex .none).SourceAt r (witness order) 1) :
    r.CoveredByVariants [] [chart r qId true, chart r uId false] .complex := by
  refine ⟨by simp, ?_, ⟨.none, witness order, 1, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    have hF := ht.2
    simp only [CoverageReading.complex, CalculusRule.varyingVariables, hh] at hF
    by_cases hz : env "c" = 0
    · have hb := ht.1 _ hc
      read_degree [hz] at hb
      refine ⟨chart r uId false, by simp, ?_, ?_⟩
      · intro cond hm
        simp only [chart, tests, Bool.false_eq_true, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl
        · read_degree [hz] at ⊢
        · read_degree [hb] at ⊢
      · simpa only [CoverageReading.complex, chart, h0.1, h0.2, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, hh, CalculusRule.residualIntegralHoles, integrals, List.map_cons, List.map_nil] using hF
    · refine ⟨chart r qId true, by simp, ?_, ?_⟩
      · intro cond hm
        simp only [chart, tests, ite_true, List.mem_singleton] at hm
        subst cond
        read_degree [hz] at ⊢
      · simpa only [CoverageReading.complex, chart, h0.1, h0.2, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, hh, CalculusRule.residualIntegralHoles, integrals, List.map_cons, List.map_nil] using hF

/-- Keep the literal square-root formula under the written discriminant and order tests. -/
def rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:30"
    conditions := reciprocalQuarticWrittenTests 3 4 }

/-- Lower the monomial degree by four when the quartic coefficient is nonzero. -/
def rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision : CalculusRule :=
  { rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:30"
    conditions := tests true
    result := result true
    integrals := integrals true }

/-- Lower the monomial degree by two when only the quadratic coefficient remains. -/
def rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision : CalculusRule :=
  { rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:30"
    conditions := tests false
    result := result false
    integrals := integrals false }

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision_holds_complex : rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex true)

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision_holds_complex : rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex false)

private theorem witness_upper_release : (CoverageReading.complex .none).SourceAt rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted (witness 3) 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_degree [Int.cast_neg] at ⊢
  · filter_upwards [sample] with t ⟨ht, hq⟩
    read_degree [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion, ht, Complex.slitPlane_ne_zero ht, hq] at ⊢

/-- At `c=0`, `b=i`, `a=1`, the written discriminant is negative but the result divides by zero. -/
theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted) rfl ?_ (witness 3) 1 witness_upper_release.1 witness_upper_release.2 ?_
  · intro i hi
    simp [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_degree [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion] at ⊢

theorem rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision, rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision] .complex :=
  covers (qId := "integration.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuarticDivision") (uId := "integration.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionByQuadraticDivision")
    (by simp [rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests]) rfl ⟨rfl, rfl⟩ witness_upper_release

/-- Keep the literal square-root formula under the written discriminant and order tests. -/
def rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:31"
    conditions := reciprocalQuarticWrittenTests 1 3 }

/-- Lower the monomial degree by four when the quartic coefficient is nonzero. -/
def rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision : CalculusRule :=
  { rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:31"
    conditions := tests true
    result := result true
    integrals := integrals true }

/-- Lower the monomial degree by two when only the quadratic coefficient remains. -/
def rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision : CalculusRule :=
  { rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:31"
    conditions := tests false
    result := result false
    integrals := integrals false }

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision_holds_complex : rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex true)

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision_holds_complex : rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex false)

private theorem witness_lower_release : (CoverageReading.complex .none).SourceAt rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted (witness 1) 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_degree [Int.cast_neg] at ⊢
  · filter_upwards [sample] with t ⟨ht, hq⟩
    read_degree [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion, ht, Complex.slitPlane_ne_zero ht, hq] at ⊢

/-- At `c=0`, `b=i`, `a=1`, the written discriminant is negative but the result divides by zero. -/
theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted) rfl ?_ (witness 1) 1 witness_lower_release.1 witness_lower_release.2 ?_
  · intro i hi
    simp [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_degree [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansion] at ⊢

theorem rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision, rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision] .complex :=
  covers (qId := "integration.rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuarticDivision") (uId := "integration.rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionByQuadraticDivision")
    (by simp [rubi01_02_02_02Rule031XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests]) rfl ⟨rfl, rfl⟩ witness_lower_release

/-- Keep the literal square-root formula under the written discriminant and order tests. -/
def rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:24"
    conditions := reciprocalQuarticWrittenTests 3 4 }

/-- Lower the monomial degree by four when the quartic coefficient is nonzero. -/
def rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:24"
    conditions := tests true
    result := result true
    integrals := integrals true }

/-- Lower the monomial degree by two when only the quadratic coefficient remains. -/
def rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:24"
    conditions := tests false
    result := result false
    integrals := integrals false }

theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision_holds_complex : rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex true)

theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision_holds_complex : rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex false)

private theorem witness_upper_legacy : (CoverageReading.complex .none).SourceAt rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted (witness 3) 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_degree [Int.cast_neg] at ⊢
  · filter_upwards [sample] with t ⟨ht, hq⟩
    read_degree [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion, ht, Complex.slitPlane_ne_zero ht, hq] at ⊢

/-- At `c=0`, `b=i`, `a=1`, the written discriminant is negative but the result divides by zero. -/
theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted) rfl ?_ (witness 3) 1 witness_upper_legacy.1 witness_upper_legacy.2 ?_
  · intro i hi
    simp [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_degree [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion] at ⊢

theorem rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision, rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision] .complex :=
  covers (qId := "integration.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuarticDivision") (uId := "integration.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionByQuadraticDivision")
    (by simp [rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests]) rfl ⟨rfl, rfl⟩ witness_upper_legacy

/-- Keep the literal square-root formula under the written discriminant and order tests. -/
def rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:25"
    conditions := reciprocalQuarticWrittenTests 1 3 }

/-- Lower the monomial degree by four when the quartic coefficient is nonzero. -/
def rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:25"
    conditions := tests true
    result := result true
    integrals := integrals true }

/-- Lower the monomial degree by two when only the quadratic coefficient remains. -/
def rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision : CalculusRule :=
  { rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted with
    id := "integration.rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:25"
    conditions := tests false
    result := result false
    integrals := integrals false }

theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision_holds_complex : rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex true)

theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision_holds_complex : rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex false)

private theorem witness_lower_legacy : (CoverageReading.complex .none).SourceAt rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted (witness 1) 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_degree [Int.cast_neg] at ⊢
  · filter_upwards [sample] with t ⟨ht, hq⟩
    read_degree [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion, ht, Complex.slitPlane_ne_zero ht, hq] at ⊢

/-- At `c=0`, `b=i`, `a=1`, the written discriminant is negative but the result divides by zero. -/
theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted) rfl ?_ (witness 1) 1 witness_lower_legacy.1 witness_lower_legacy.2 ?_
  · intro i hi
    simp [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro Φ
    read_degree [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansion] at ⊢

theorem rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision, rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision] .complex :=
  covers (qId := "integration.rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuarticDivision") (uId := "integration.rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionByQuadraticDivision")
    (by simp [rubi01_02_02_02UnreleasedRule025XPowerOverQuarticTrinomialExpansionAsPrinted, reciprocalQuarticWrittenTests]) rfl ⟨rfl, rfl⟩ witness_lower_legacy

end OSR.Rubi
