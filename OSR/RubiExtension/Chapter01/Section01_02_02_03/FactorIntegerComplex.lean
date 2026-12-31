module

public import OSR.RubiExtension.Chapter01.Section01_02_02_03.Factor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.VaryingCuts

@[expose] public section

/-! # An even quartic to an integer power, without a condition on the discriminant

`FactorIntegerGeneral` and `FactorIntegerReal` factor the quartic if its discriminant is
nonnegative.  Over ℂ the constant `Sqrt[b^2-4*a*c]` has a value for every discriminant, and an
integer power distributes over the product with no phase, so that no condition but `c ≠ 0` is needed.
A quartic with symbols for coefficients is factored only by these rules. -/

namespace OSR.RubiExtension.Trinomials.Unweighted

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open Written (add mul neg root x a c pwr product quarticFor discrFor baseFor)

def integerComplexFor (literal : Bool) : CalculusRule where
  id := "integration.rubiExtension01_02_02_03FactorInteger" ++ if literal then "LiteralComplex" else "Complex"
  shape := .antiderivRec
  x := "x"
  body := mul carrier (pwr (quarticFor literal))
  result := mul (.pow (mul (.int 4) c) (neg (.var "p"))) (.var "I1")
  integrals := [("I1", mul carrier (product (baseFor literal (root (discrFor literal)))
    (baseFor literal (neg (root (discrFor literal))))))]
  independent := if literal then ["a", "c", "d", "e", "p", "q"] else ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.ne c (.int 0), .int (.var "p")]
  priority := 100000
  description := "Factor an even quartic with an integer power for every discriminant"
  provenance := ⟨.derived, []⟩

abbrev integerComplexRule := integerComplexFor false
abbrev integerLiteralComplexRule := integerComplexFor true

private noncomputable abbrev complexField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private noncomputable abbrev complexPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
private abbrev InDomain (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (complexField E) (complexPowers E) PrincipalDomain.complex ["x", "I1"]

/-- The coefficient of `x^2`, which the literal pattern does not have. -/
private def middle (literal : Bool) (env : String → ℂ) : ℂ := if literal then 0 else env "b"

private noncomputable def rootValue (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) : ℂ :=
  (complexField E).root (middle literal env ^ 2 + -1 * (4 * env "a" * env "c")) 2

private theorem body_value (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) :
    (InDomain E (Function.update env "x" v) (integerComplexFor literal).body ↔
      (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q") ∧
      (complexPowers E).powDefined (env "a" + middle literal env * v ^ 2 + env "c" * v ^ 4) (env "p")) ∧
    evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" v) (integerComplexFor literal).body =
      (complexPowers E).pow (env "d" + env "e" * v ^ 2) (env "q") *
      (complexPowers E).pow (env "a" + middle literal env * v ^ 2 + env "c" * v ^ 4) (env "p") := by
  have L := InterpretationLaws.complexWithHeads E
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  cases literal <;> simp (config := { decide := true }) [integerComplexFor, middle, carrier, quarticFor,
    Written.quartic, Written.evenQuartic, pwr, x, add, mul, a, Written.b, c, Written.sq, InDomain, HasValueOffCuts,
    Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, L.pow.pow_two, h4]

private theorem factors_value (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) :
    let H := mul carrier (product (baseFor literal (root (discrFor literal)))
      (baseFor literal (neg (root (discrFor literal)))))
    let U := 2 * env "c" * v ^ 2 + middle literal env + rootValue literal E env
    let V := 2 * env "c" * v ^ 2 + middle literal env + -1 * rootValue literal E env
    (InDomain E (Function.update env "x" v) H ↔
      (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q") ∧
      (complexPowers E).powDefined U (env "p") ∧ (complexPowers E).powDefined V (env "p")) ∧
    evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" v) H =
      (complexPowers E).pow (env "d" + env "e" * v ^ 2) (env "q") *
      ((complexPowers E).pow U (env "p") * (complexPowers E).pow V (env "p")) := by
  have L := InterpretationLaws.complexWithHeads E
  cases literal <;> simp (config := { decide := true }) [middle, rootValue, carrier, product, baseFor, discrFor,
    Written.base, Written.evenBase, Written.discr, Written.evenDiscr, root, neg, pwr, x, add, mul, a, Written.b, c,
    Written.sq, InDomain, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, L.pow.pow_two,
    PrincipalDomain.complex, intValue?_eq_some_iff]

theorem integer_complex_for_holds (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (integerComplexFor literal) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  let P := complexPowers E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    show (integerComplexFor literal).shape = .antiderivRec from rfl,
    show (integerComplexFor literal).offCutComplex = [] from rfl,
    show (integerComplexFor literal).excluded = [] from rfl,
    show (integerComplexFor literal).x = "x" from rfl,
    ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  have hc₀ : env "c" ≠ 0 := by
    simpa [c, evalWithPowers] using (hc (.ne c (.int 0)) (by simp [integerComplexFor])).2.2
  obtain ⟨j, hj⟩ := (hc (.int (.var "p")) (by simp [integerComplexFor])).2
  have hj : env "p" = j := by simpa [evalWithPowers] using ((complexField E).toInt?_eq _ _).1 hj
  let B := middle literal env
  let s := rootValue literal E env
  let Q := fun v : ℂ => env "a" + B * v ^ 2 + env "c" * v ^ 4
  let U := fun v : ℂ => 2 * env "c" * v ^ 2 + B + s
  let V := fun v : ℂ => 2 * env "c" * v ^ 2 + B + -1 * s
  have eqQ (v : ℂ) : Q v = (4 * env "c")⁻¹ * (U v * V v) :=
    Written.scaled_factor hc₀ (complex_root_sq E _) v
  have powInt (z : ℂ) : P.pow z (env "p") = z ^ j := by rw [hj]; exact L.pow.pow_int z j
  have regular (v : ℂ) (hv : P.powDefined (Q v) (env "p")) :
      P.powDefined (U v) (env "p") ∧ P.powDefined (V v) (env "p") := by
    have hQ := L.pow.ne_zero _ _ hv
    rw [eqQ v] at hQ
    have h := mul_ne_zero_iff.1 (right_ne_zero_of_mul hQ)
    rw [hj]
    exact ⟨(L.pow_int_defined_iff_ne_zero j).2 h.1, (L.pow_int_defined_iff_ne_zero j).2 h.2⟩
  have hF' := hF.mono fun v h => (body_value literal E env v).1.1 h
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro i hi
    obtain rfl : i = _ := List.mem_singleton.1 hi
    exact hF'.mono fun v hv => (factors_value literal E env v).1.2 ⟨hv.1, regular v hv.2⟩
  · refine Eventually.of_forall fun v => ?_
    have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc₀
    simp (config := { decide := true }) [integerComplexFor, neg, mul, c, HasValueOffCuts, Expr.variesWith,
      Expr.varList, Expr.closed, evalWithPowers, assignmentWithIntegralValues, PrincipalDomain.complex, hc₀,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
  · have h := hΦ _ (List.mem_singleton.2 rfl)
    rw [(factors_value literal E env t).2] at h
    rw [(body_value literal E env t).2]
    change HasDerivAt _ (P.pow (env "d" + env "e" * t ^ 2) (env "q") *
      (P.pow (U t) (env "p") * P.pow (V t) (env "p"))) t at h
    change HasDerivAt _ (P.pow (env "d" + env "e" * t ^ 2) (env "q") * P.pow (Q t) (env "p")) t
    have hm := h.const_mul (P.pow (4 * env "c") (-1 * env "p"))
    refine (hm.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · have hs : P.pow (4 * env "c") (-1 * env "p") = ((4 * env "c") ^ j)⁻¹ := by
        rw [hj, show (-1 : ℂ) * j = ((-j : ℤ) : ℂ) by push_cast; ring, L.pow.pow_int, zpow_neg]
      have hq : Q t ^ j = ((4 * env "c") ^ j)⁻¹ * (U t ^ j * V t ^ j) := by
        rw [eqQ, mul_zpow, inv_zpow, mul_zpow (U t)]
      rw [hs, powInt, powInt, powInt, hq]
      ring
    · simp [integerComplexFor, neg, mul, c, evalWithPowers, assignmentWithIntegralValues]
      exact .inl rfl

theorem integerComplexRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerComplexRule .complex :=
  integer_complex_for_holds false

theorem integerLiteralComplexRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerLiteralComplexRule .complex :=
  integer_complex_for_holds true

end OSR.RubiExtension.Trinomials.Unweighted
