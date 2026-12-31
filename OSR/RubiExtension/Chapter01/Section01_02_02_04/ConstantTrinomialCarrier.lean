module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicRules
import OSR.Toolkit.ConstantFactor

@[expose] public section

namespace OSR.RubiExtension.Trinomials.ConstantCarrier

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open WrittenConic (x d m p q mul quartic)

def monomial : Expr := .pow (mul (.var "f") x) m
def scalar : Expr := .pow d q
def quarticPower : Expr := .pow (quartic x) p

/-- The constant-factor normalization specialized to a weighted quartic
retains the original sheet; this is not an additional Rubi fallback. -/
def rule : CalculusRule where
  id := "constantWeightedQuartic"
  x := "x"
  shape := .antiderivRec
  body := mul (mul monomial scalar) quarticPower
  result := mul scalar (.var "I1")
  independent := ["a", "b", "c", "d", "f", "m", "p", "q"]
  conditions := []
  integrals := [("I1", mul monomial quarticPower)]
  priority := 100000
  description := "Remove a literal constant binomial power before dispatching the quartic"
  provenance := ⟨.derived, []⟩

private theorem reduction {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P rule.x rule.conditions rule.body rule.result rule.integrals := by
  refine L.reduction_holds_of_constant_quotient (n := "I1") (by decide) ?_ ?_
  · intro env _ t h
    change (TermIsDefined I P (Function.update env "x" t) monomial ∧
      TermIsDefined I P (Function.update env "x" t) scalar) ∧
      TermIsDefined I P (Function.update env "x" t) quarticPower at h
    refine ⟨?_, h.1.2, ?_⟩
    · exact ⟨⟨h.1.1, h.2⟩, trivial⟩
    · change exprValue I P _ scalar * (exprValue I P _ monomial * exprValue I P _ quarticPower) = _
      change _ * (_ * _) = (_ * _) * _
      ring
  · intro env _ t u _ _
    simp only [scalar, d, q, exprValue, Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "q" ≠ "x")]

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact reduction (InterpretationLaws.realWithHeads E)

theorem rule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] rule .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, rule,
    ne_self_iff_false, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf]
  refine ⟨fun _ _ _ => trivial, ?_⟩
  intro env t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hF.mono fun v hv => ⟨hv.1.1, hv.2⟩
  have hC (v : ℂ) : evalWithPowers I P (Function.update env "x" v) scalar =
      evalWithPowers I P env scalar := by
    simp [scalar, d, q, evalWithPowers]
  have hRead (v : ℂ) : evalWithPowers I P (assignmentWithIntegralValues env ["I1"] Φ "x" v)
      (mul scalar (.var "I1")) = evalWithPowers I P env scalar * Φ "I1" v := by
    simp [mul, scalar, d, q, evalWithPowers, assignmentWithIntegralValues]
  constructor
  · refine hF.mono fun v hv => ?_
    have h := hv.1.2
    change HasValueOffCuts I P .complex rule.varyingVariables (Function.update env "x" v) scalar at h
    change HasValueOffCuts I P .complex rule.varyingVariables
      (assignmentWithIntegralValues env ["I1"] Φ "x" v) scalar ∧ True
    refine ⟨?_, trivial⟩
    simpa [scalar, d, q, HasValueOffCuts, evalWithPowers, assignmentWithIntegralValues] using h
  · have h := (hΦ ("I1", mul monomial quarticPower) (by simp)).const_mul (evalWithPowers I P env scalar)
    refine (h.congr_of_eventuallyEq (.of_forall hRead)).congr_deriv ?_
    change _ * (evalWithPowers I P _ monomial * evalWithPowers I P _ quarticPower) =
      (evalWithPowers I P _ monomial * evalWithPowers I P _ scalar) * evalWithPowers I P _ quarticPower
    rw [hC]
    ring

end OSR.RubiExtension.Trinomials.ConstantCarrier
