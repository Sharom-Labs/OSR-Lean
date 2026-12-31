module

public import OSR.Toolkit.AffineDegreeDropReciprocal
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Reading written reciprocal selectors on the complex source

A negative discriminant allows actual degree loss on the complex source.
Normalize at the actual degree instead of evaluating a vanished leading
coefficient in a root. For binomials, a negative product forces the
constant ratio used by a square root to be nonzero, even on its cut.
-/

namespace OSR.Toolkit.WrittenReciprocalCharts

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.AffineDegreeDropReciprocal (discriminant hasDiscriminant)

local notation "v" => Expr.var
local notation "z" => Expr.int
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local notation "sqₑ" => fun u => Expr.pow u (z 2)

local notation "invₑ" => fun u => Expr.pow u (z (-1))
local notation "sqrtₑ" => fun u => Expr.app2 BinaryOperation.root u (z 2)

def degreeDropWitness (s : String) : ℂ :=
  if s = "c" then 0 else if s = "b" then Complex.I else 1

theorem quadratic_source_near : ∀ᶠ t : ℂ in 𝓝 1, 1 + Complex.I * t^2 ≠ 0 := by
  have hq : ContinuousAt (fun t : ℂ => 1 + Complex.I * t^2) 1 := by fun_prop
  exact hq.eventually_ne (by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr)

scoped macro "read_written_reciprocal_quartic" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [degreeDropWitness, $ts,*, CoverageReading.complex, HasValueOffCuts, ConditionHoldsWithPrincipalValues,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complex,
    PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Function.update, assignmentWithIntegralValues,
    Complex.cpow_neg_one, Complex.cpow_natCast, Complex.I_sq, intValue?_eq_some_iff,
    hasDiscriminant, discriminant, CompletedSquareReciprocal.a, CompletedSquareReciprocal.b, CompletedSquareReciprocal.c])

open OSR.Toolkit.CompletedSquareReciprocal (quarticY quarticY₂ quarticTests normalizedReciprocal quartic_reduction)
open OSR.Toolkit.AffineDegreeDropReciprocal (tests normalized lower)

/-- Normalize the reciprocal at its actual degree, leaving the weight unchanged. -/
def chart (r : CalculusRule) (id : String) (W : Expr) (quartic : Bool) : CalculusRule :=
  { r with
    id := id
    conditions := if quartic then quarticTests else tests
    result := v "I1"
    integrals := [("I1", W *ₑ (if quartic then normalizedReciprocal quarticY else normalized quarticY))] }

abbrev quadraticWeight := v "d" +ₑ v "e" *ₑ quarticY

theorem covers {r : CalculusRule} {qId aId : String} {W : Expr}
    (hc : hasDiscriminant ∈ r.conditions)
    (hh : r.residualIntegralHoles = ["I1", "I2"])
    (hbody : ∀ (E : HeadInterpretation ℂ) ρ,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex [r.x, "I1", "I2"] ρ r.body →
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex [r.x, "I1"] ρ r.body)
    (h0 : r.excluded = [] ∧ r.offCutComplex = [])
    (hw : (CoverageReading.complex .none).SourceAt r degreeDropWitness 1) :
    r.CoveredByVariants [] [chart r qId W true, chart r aId W false] .complex := by
  refine ⟨by simp, ?_, ⟨.none, degreeDropWitness, 1, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    have hF := ht.2
    simp only [CoverageReading.complex, CalculusRule.varyingVariables, hh] at hF
    by_cases hz : env "c" = 0
    · have hd := ht.1 _ hc
      have hb : env "b" ≠ 0 := by
        intro hb
        exact hd.2.2 (by simp [hasDiscriminant, discriminant, CompletedSquareReciprocal.a, CompletedSquareReciprocal.b,
          CompletedSquareReciprocal.c, evalWithPowers, hz, hb, (InterpretationLaws.complexWithHeads E).pow.pow_two])
      refine ⟨chart r aId W false, by simp, ?_, ?_⟩
      · intro test hm
        simp only [chart, AffineDegreeDropReciprocal.tests, Bool.false_eq_true, ite_false,
          List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl
        · read_written_reciprocal_quartic [AffineDegreeDropReciprocal.zeroLeading, hz]
        · read_written_reciprocal_quartic [AffineDegreeDropReciprocal.nonzeroLinear, hb]
      · simpa only [CoverageReading.complex, chart, h0.1, h0.2, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, hh, CalculusRule.residualIntegralHoles, List.map_cons, List.map_nil] using hF.mono (fun _ h => hbody E _ h)
    · refine ⟨chart r qId W true, by simp, ?_, ?_⟩
      · intro test hm
        simp only [chart, CompletedSquareReciprocal.quarticTests, ite_true, List.mem_singleton] at hm
        subst test
        read_written_reciprocal_quartic [CompletedSquareReciprocal.genuine, hz]
      · simpa only [CoverageReading.complex, chart, h0.1, h0.2, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          CalculusRule.varyingVariables, hh, CalculusRule.residualIntegralHoles, List.map_cons, List.map_nil] using hF.mono (fun _ h => hbody E _ h)

theorem reduction_under_written_tests {r : CalculusRule} {cs : List Condition}
    (hshape : r.shape = .antiderivRec)
    (himp : ∀ env : String → ℂ,
      (∀ c ∈ cs, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) →
      ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c)
    (h : r.HoldsForAllExponents .complex) :
    ({r with conditions := cs}).HoldsForAllExponents .complex := by
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, hshape,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at h ⊢
  exact fun env hc => h env (himp env hc)

theorem root_guard_of_product (env : String → ℂ)
    (u w : String) (k : ℤ) (hk : k ≠ 0)
    (hn : FieldInterpretation.complex.lt (env u * env w) 0) :
    ConditionHoldsWithPrincipalValues FieldInterpretation.complex
      PowerExtension.complex .complex env
      (.ne (sqrtₑ (z k *ₑ v u *ₑ invₑ (v w))) (z 0)) := by
  have h : env u * env w ≠ 0 := by
    intro hzero
    rw [hzero] at hn
    exact (lt_irrefl (0 : ℝ)) hn.2.2
  have hw := right_ne_zero_of_mul h
  have hu := left_ne_zero_of_mul h
  have hint : ∃ n : ℤ, (-1 : ℂ) = ↑n ∧ (n < 0 → env w ≠ 0) := ⟨-1, by simp [hw]⟩
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.variesWith,
    Expr.varList, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, FieldInterpretation.complex,
    PowerExtension.complex,
    Complex.cpow_neg_one, complex_sqrt_eq_zero, hint, hu, hw, hk']

end OSR.Toolkit.WrittenReciprocalCharts
