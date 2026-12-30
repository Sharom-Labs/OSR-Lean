module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsStandaloneQuadraticRootProduct
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule012AndUnreleasedRule015AndVersion4_16Rules004To008
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Quadratic factorizations in which the leading coefficient vanishes

The discriminant is then `b²`, so the square selector does not prevent
this case. In fact one of the two printed linear factors is identically
zero. Remove the quadratic term only in the new residual integral, not
in the source expression.
-/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace QuadraticFactorizationDegeneracy

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pw := Expr.pow
abbrev inv (e : Expr) := pw e (z (-1))
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev x := v "x"
abbrev p := v "p"
abbrev normalizedLinear := add a (mul b x)
abbrev quadraticExpr := add normalizedLinear (mul c (pw x (z 2)))
abbrev discriminantExpr := add (pw b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev rootScale := Expr.app2 .root discriminantExpr (z 2)
abbrev zeroQuadratic : List Condition := [.eq c (z 0)]
abbrev positiveIntegralOrder : List Condition := [.int p, .gt p (z 0)]
abbrev affineResult := v "I1"

end QuadraticFactorizationDegeneracy

open QuadraticFactorizationDegeneracy

/-- normalizedLinear sparse quadratic power reduces to an affine power at zero leading coefficient. -/
def rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient : CalculusRule := { rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting with
  id := rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting.id ++ "AtZeroLeadingCoefficient"
  conditions := zeroQuadratic
  result := affineResult
  integrals := [("I1", pw normalizedLinear p)] }

section
variable {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- This reduction includes a constant affine source. -/
private theorem affine_power_reduction15 (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" zeroQuadratic (pw quadraticExpr p) affineResult [("I1", pw normalizedLinear p)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  have hz : env "c" = 0 := by simpa [c, v, z, exprValue] using hc.1.2.2
  simpa [affineResult, AllIntegrandsDefined, TermIsDefined, assignmentWithIntegrals,
    exprValue, Expr.closed, hz, quadraticExpr, normalizedLinear, a, b, c, x, v, z, p, add, mul, pw] using ht

end

theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient_holds_real : rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (affine_power_reduction15 InterpretationLaws.real)

theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient_holds_complex : rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (affine_power_reduction15 InterpretationLaws.complex)

/-- The source is defined on a neighborhood; the failure
    is not a convention at the only admissible evaluation point. -/
private theorem common_source_near_one : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+1*t+0*t^2 := by
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  simpa only [one_mul, zero_mul, add_zero] using add_pos zero_lt_one ht

/-- Mathematical test envelope: a positive integral order, nonzero
    discriminant, and a rational square root. This does not model the
    syntactic decisions of Rubi's `PerfectSquareQ` on symbolic inputs. -/
def rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted : CalculusRule := { rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting with
  id := rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting.id ++ "AsPrinted"
  conditions := .ne discriminantExpr (z 0) :: .rat rootScale :: positiveIntegralOrder }

private abbrev sample : String → ℝ := fun k => if k = "c" then 0 else 1

/-- Both the wide envelope and the literal numeric square test accept this witness. -/
private theorem real_witness15 (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted sample 1 := by
  let L := InterpretationLaws.realWithHeads E
  constructor
  · intro k hk
    apply (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    simp only [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted, positiveIntegralOrder, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · norm_num [ConditionHolds, TermIsDefined, exprValue, sample, discriminantExpr, a, b, c, v, z, pw, add, mul]
    · change DefinedWithPowers _ _ sample rootScale ∧ ∃ q : ℚ, evalWithPowers _ _ sample rootScale = (q : ℝ)
      have hint : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
      refine ⟨?_, 1, ?_⟩ <;>
        norm_num [rootScale, discriminantExpr, a, b, c, v, z, pw, add, mul, sample, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Expr.closed, hint, PowerExtension.realWithHeads, PowerExtension.real]
    · exact ⟨trivial, 1, by norm_num [exprValue, sample, p, v]⟩
    · norm_num [ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, sample, p, v, z]
  · filter_upwards [common_source_near_one] with t ht
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted, rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting, sample,
      TermIsDefined, Expr.closed, exprValue, PowerExtension.realWithHeads]
    exact Or.inl (by simpa using ht)

/-- Written #15 divides by a zero coefficient at the explicit rational-square witness. -/
noncomputable def rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written coefficient divides by zero at a regular affine source with discriminant 1. -/
theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  let L := InterpretationLaws.realWithHeads E
  obtain ⟨hc, hF⟩ := real_witness15 E
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted) rfl ?_
    sample 1 hc hF ?_ (h.2 E (by simp [HeadInterpretation.Admits, rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted.heads]))
  · intro i hi
    simp only [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted, rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting,
      List.mem_singleton] at hi
    subst i
    rfl
  · intro Φ hG
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
    norm_num [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted, rubi01_02_01_01UnreleasedRule015QuadraticPowerRewriting,
      TermIsDefined, exprValue, Expr.closed, assignmentWithIntegralValues, sample,
      PowerExtension.realWithHeads] at ht

/-- The existing nonzero-lead rule and the affine rule cover the real
    square envelope, with no extra exclusion on the source. -/
theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted_covered_by_variants_real : CalculusRule.CoveredByVariants rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted []
    [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot, rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨HeadInterpretation.none, sample, 1, by simp [HeadInterpretation.Admits], real_witness15 _⟩
  · intro E _ env t ht
    have hd : DefinedWithPowers _ (PowerExtension.realWithHeads E) env rootScale := (ht.1 (.rat rootScale) (by simp [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted])).1
    have hp := ht.1 (.int p) (by simp [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAsPrinted, positiveIntegralOrder])
    by_cases hz : env "c" = 0
    · refine ⟨rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtZeroLeadingCoefficient, by simp, ?_, ht.2⟩
      intro k hk
      rw [show k = .eq c (z 0) from List.mem_singleton.mp hk]
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using hz⟩
    · refine ⟨rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot,
        by simp, ?_, ht.2⟩
      intro k hk
      simp only [rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot,
        List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact hp
      · exact ⟨trivial, trivial, by simpa [evalWithPowers] using hz⟩
      · exact hd

end OSR.Rubi
