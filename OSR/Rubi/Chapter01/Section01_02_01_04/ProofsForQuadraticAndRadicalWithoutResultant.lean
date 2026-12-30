module

public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsWithPrincipalValues
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-! # Split the actual denominator, not the pair's resultant

The three historical expansions divide by the square root of the resultant
between two quadratics. The source need not be singular where this constant
vanishes. Split the denominator into linear factors, preserving the square
root of the other quadratic, or normalize the affine denominator when its
quadratic coefficient vanishes.
-/

namespace OSR.Rubi.QuadraticAndRadicalWithoutResultant
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

inductive Form where
  | both | firstBinomial | secondBinomial

abbrev parent : Form → CalculusRule
  | .both => rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion
  | .firstBinomial => rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion
  | .secondBinomial => rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion

abbrev splitRule : Form → CalculusRule
  | .both => rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion
  | .firstBinomial => rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion
  | .secondBinomial => rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev divE := Expr.app2 .div
abbrev powE := Expr.pow
abbrev squareExpr (a : Expr) := powE a (z 2)
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev diff (x y : Expr) := add x (mul (z (-1)) y)
abbrev disc := add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev otherDisc := add (squareExpr e) (mul (mul (mul (z (-1)) (z 4)) d) f)
abbrev negAC := mul (mul (z (-1)) a) c
abbrev cross := diff (mul c e) (mul b f)

abbrev writtenTests : Form → List Condition
  | .both => [.ne disc (z 0), .ne otherDisc (z 0), .ne cross (z 0), .gt (z 0) disc]
  | .firstBinomial => [.ne otherDisc (z 0), .gt (z 0) negAC]
  | .secondBinomial => [.ne disc (z 0), .gt (z 0) disc]

/-- The original 4.17.3.0 selectors, not the generated resultant guard. -/
def printedFor (r : CalculusRule) (form : Form) : CalculusRule := { r with
  id := r.id ++ "AsPrinted"
  conditions := writtenTests form }

abbrev asPrinted (form : Form) : CalculusRule := printedFor (parent form) form

/-- Reuse the existing split proofs without factoring the other quadratic
or changing its square-root branch. Only the discharge of selectors is new. -/
def splitFor (r : CalculusRule) (form : Form) : CalculusRule := { r with
  id := r.id ++ "SplitDenominator"
  conditions := (splitRule form).conditions
  result := (splitRule form).result
  integrals := (splitRule form).integrals }

abbrev splitDenominator (form : Form) : CalculusRule := splitFor (parent form) form

abbrev back := divE (sub x a) b
abbrev coordinate := add a (mul b x)
abbrev affineParent (secondBinomial : Bool) := parent (if secondBinomial then .secondBinomial else .both)
abbrev atInverse (secondBinomial : Bool) := if secondBinomial then add d (mul f (squareExpr back))
  else add (add d (mul e back)) (mul f (squareExpr back))
abbrev affineResidual (secondBinomial : Bool) :=
  powE (mul x (.app2 .root (atInverse secondBinomial) (z 2))) (z (-1))

/-- The affine denominator becomes the coordinate itself. Compose the same
radical with the inverse affine map, without splitting its branch. -/
def affineFor (r : CalculusRule) (secondBinomial : Bool) : CalculusRule := { r with
  id := r.id ++ "AffineDenominatorCoordinate"
  shape := .antiderivSubst
  conditions := [.eq c (z 0), .ne b (z 0)]
  result := mul (divE (z 1) b) (.var "I1")
  substs := [("I1", coordinate)]
  integrals := [("I1", affineResidual secondBinomial)] }

abbrev affineDenominator (secondBinomial : Bool) : CalculusRule := affineFor (affineParent secondBinomial) secondBinomial

/-- All the split results are already certified for the same integrand,
including principal values of constant square roots on their cuts. -/
theorem split_holds_complex (form : Form) : (splitDenominator form).HoldsForAllExponents .complex := by
  cases form
  · exact rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex
  · exact (rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex.2
      HeadInterpretation.none (by simp [HeadInterpretation.Admits,
        rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads])).2.2
  · exact rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex

/-- When the first discriminant is nonzero, the denominator is either a
true quadratic or an invertible affine coordinate. -/
theorem affine_or_quadratic {K : Type} [Field K] {a b c : K}
    (hΔ : b^2-4*a*c ≠ 0) : c ≠ 0 ∨ (c = 0 ∧ b ≠ 0) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact .inr ⟨rfl, fun hb => hΔ (by simp [hb])⟩
  · exact .inl hc

/-- The inverse affine map sends a substituted source point back to that
point exactly, so it preserves the radicand and its principal branch. -/
theorem back_at_coordinate {K : Type} [Field K] {a b t : K} (hb : b ≠ 0) :
    (a+b*t-a)/b = t := by
  field_simp [hb]
  ring


section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

omit [CompleteSpace K] in
theorem evaluated_coordinate (env : String → K) (u : K) :
    evalWithPowers I P (Function.update env "x" u) coordinate = env "a" + env "b"*u := by
  simp [coordinate, add, mul, a, b, x, v, evalWithPowers]

omit [CompleteSpace K] in
theorem evaluated_back (env : String → K) (hb : env "b" ≠ 0) (u : K) :
    evalWithPowers I P (Function.update env "x" (env "a"+env "b"*u)) back = u := by
  simpa [back, divE, sub, x, a, b, v, evalWithPowers] using back_at_coordinate (a := env "a") (t := u) hb

/-- Local inverse transfer for the affine chart. At every nearby source
point the two radical arguments are literally equal as field values. -/
theorem affine_holds_of_laws (L : InterpretationLaws I P) (secondBinomial : Bool) :
    SubstitutionHoldsForAllExponents I P "x" (affineDenominator secondBinomial).conditions
      (affineParent secondBinomial).body (affineDenominator secondBinomial).result
      (affineDenominator secondBinomial).integrals (affineDenominator secondBinomial).substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hc t hF => ?_
  have hc0 : env "c" = 0 := by
    simpa [c, z, v, evalWithPowers] using (hc (.eq c (z 0)) (by simp [affineDenominator, affineFor])).2.2
  have hb : env "b" ≠ 0 := by
    simpa [b, z, v, evalWithPowers] using (hc (.ne b (z 0)) (by simp [affineDenominator, affineFor])).2.2
  refine ⟨1/env "b", env "b", .of_forall fun u => ?_, ?_, hb, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simpa only [evaluated_coordinate] using hasStrictDerivAt_affine (env "a") (env "b") t
  · filter_upwards [hF] with u hu
    rw [evaluated_coordinate]
    have hu' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hu
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, z, v,
        rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, Expr.closed,
        evaluated_back env hb u, back_at_coordinate (a := env "a") hb, back, divE, sub, hc0, hb, L.pow.pow_two, zpow_ofNat] at hu' ⊢ <;> tauto
  · rw [evaluated_coordinate]
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, z, v,
        rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        evalWithPowers, evaluated_back env hb t, back_at_coordinate (a := env "a") hb, hc0, L.pow.pow_two, L.pow.pow_neg_one] <;>
      field_simp [hb]
  · intro Φ u
    simp [affineDenominator, affineFor, mul, divE, b, z, v, evalWithPowers, DefinedWithPowers, hb,
      assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]

/-- The affine chart only needs a nonzero affine slope; the other quadratic
can have any discriminant. -/
theorem affine_holds_complex (secondBinomial : Bool) :
    (affineDenominator secondBinomial).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by cases secondBinomial <;> decide)
  cases secondBinomial <;> exact affine_holds_of_laws InterpretationLaws.complex _

end

private def sample (form : Form) (s : String) : ℂ := match form with
  | .secondBinomial => if s = "a" then 2 else if s = "b" then Complex.I else if s = "e" then 0 else 1
  | _ => if s = "d" then 2 else if s = "e" then Complex.I else if s = "b" then 0 else 1

local macro "radical_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, sample, asPrinted, printedFor, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
    z, v, add, mul, powE, a, b, c, d, e, f, CoverageReading.complex, evalWithPowers,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, intValue?_eq_some_iff,
    rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion,
    rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion,
    rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.I_sq, Complex.cpow_neg_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Function.update, assignmentWithIntegralValues, List.lookup] $[$loc]?)

private theorem sample_conditions (form : Form) :
    ∀ s ∈ (asPrinted form).conditions, (CoverageReading.complex HeadInterpretation.none).condition (sample form) s := by
  cases form <;> radical_witness [sample]

private theorem sample_body (form : Form) :
    ∀ᶠ t : ℂ in 𝓝 0, (CoverageReading.complex HeadInterpretation.none).defined
      (asPrinted form) (Function.update (sample form) (asPrinted form).x t) (asPrinted form).body := by
  have hU : ∀ᶠ t : ℂ in 𝓝 0, 1+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => 1+t^2) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  have hV : ∀ᶠ t : ℂ in 𝓝 0, 2+Complex.I*t+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => 2+Complex.I*t+t^2) 0 by fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  filter_upwards [hU, hV] with t hU hV
  cases form <;> radical_witness [hU, hV, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV,
    complex_sqrt_ne_zero hU, complex_sqrt_ne_zero hV]

/-- With the two polynomials `1+x²` and `2+i*x+x²`, interchanged for the
second-binomial row, the resultant is zero but the source is regular at zero. -/
theorem written_not_holds (form : Form) : ¬ (asPrinted form).HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted form)
    (by cases form <;> rfl) ?_ (sample form) 0 (sample_conditions form) ?_ ?_
  · intro i hi
    cases form <;> radical_witness [sample] at hi <;> rcases hi with rfl | rfl <;> rfl
  · simpa only [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      FieldInterpretation.complex, PowerExtension.complex] using sample_body form
  · intro Φ h
    cases form <;> have hb := h.1.1.2 <;>
      radical_witness [ComplexFunctions.sqrt, Complex.zero_cpow] at hb

/-- The same witness makes the written source range inhabited for coverage. -/
theorem inhabited_written (form : Form) :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex [] ∧ (CoverageReading.complex E).SourceAt (asPrinted form) env t :=
  ⟨HeadInterpretation.none, sample form, 0, by simp [HeadInterpretation.Admits],
    sample_conditions form, sample_body form⟩

end OSR.Rubi.QuadraticAndRadicalWithoutResultant
