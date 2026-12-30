module

public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsWithPrincipalValues
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.FractionalPower.PrincipalValues.VaryingCuts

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
abbrev add := Expr.app2 BinaryOperation.add
abbrev sub := Expr.app2 BinaryOperation.sub
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev divE := Expr.app2 BinaryOperation.div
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
def asPrinted (form : Form) : CalculusRule := { parent form with
  id := (parent form).id ++ "AsPrinted"
  conditions := writtenTests form }

/-- Reuse the existing split proofs without factoring the other quadratic
or changing its square-root branch. Only the discharge of selectors is new. -/
def splitDenominator (form : Form) : CalculusRule := { parent form with
  id := (parent form).id ++ "SplitDenominator"
  conditions := (splitRule form).conditions
  result := (splitRule form).result
  integrals := (splitRule form).integrals }

abbrev back := divE (sub x a) b
abbrev coordinate := add a (mul b x)
abbrev affineParent (secondBinomial : Bool) := parent (if secondBinomial then .secondBinomial else .both)
abbrev atInverse (secondBinomial : Bool) := if secondBinomial then add d (mul f (squareExpr back))
  else add (add d (mul e back)) (mul f (squareExpr back))
abbrev affineResidual (secondBinomial : Bool) :=
  powE (mul x (.app2 .root (atInverse secondBinomial) (z 2))) (z (-1))

/-- The affine denominator becomes the coordinate itself. Compose the same
radical with the inverse affine map, without splitting its branch. -/
def affineDenominator (secondBinomial : Bool) : CalculusRule := { affineParent secondBinomial with
  id := (affineParent secondBinomial).id ++ "AffineDenominatorCoordinate"
  shape := .antiderivSubst
  conditions := [.eq c (z 0), .ne b (z 0)]
  result := mul (divE (z 1) b) (.var "I1")
  substs := [("I1", coordinate)]
  integrals := [("I1", affineResidual secondBinomial)] }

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
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

theorem evaluated_coordinate (env : String → K) (u : K) :
    evalWithPowers I P (Function.update env "x" u) coordinate = env "a" + env "b"*u := by
  simp [coordinate, add, mul, a, b, x, v, evalWithPowers]

theorem evaluated_back (env : String → K) (hb : env "b" ≠ 0) (u : K) :
    evalWithPowers I P (Function.update env "x" (env "a"+env "b"*u)) back = u := by
  simpa [back, divE, sub, x, a, b, v, evalWithPowers] using back_at_coordinate (a := env "a") (t := u) hb

end

/-- The singleton substitution chain rule on an explicit local domain. -/
theorem substitution_on_domain_of_local {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x n : String} {cs : List Condition}
    {F G H g : Expr} {r : CalculusRule}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    (hr : r.shape = .antiderivSubst) (hx : r.x = x) (hc : r.conditions = cs)
    (hG : r.result = G) (hi : r.integrals = [(n, H)]) (hs : r.substs = [(n, g)])
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env x v) F) → ∃ c g' : 𝕜,
        (∀ᶠ v in 𝓝 t, D (Function.update env x v) g) ∧
        HasStrictDerivAt (fun v => evalWithPowers I P (Function.update env x v) g) g' t ∧ g' ≠ 0 ∧
        (∀ᶠ v in 𝓝 t, D
          (Function.update env x (evalWithPowers I P (Function.update env x v) g)) H) ∧
        evalWithPowers I P (Function.update env x t) F = c * (evalWithPowers I P
          (Function.update env x (evalWithPowers I P (Function.update env x t) g)) H * g') ∧
        ∀ (Φ : String → 𝕜 → 𝕜) (v : 𝕜),
          D (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G ∧
          evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G =
            c * Φ n (evalWithPowers I P (Function.update env x v) g)) :
    r.HoldsOnDomain I P D C F := by
  simp only [CalculusRule.HoldsOnDomain, hr, hx, hc, hG, hi, hs]
  intro env hcs t hF
  obtain ⟨c, g', hg, hd, hg', hH, hFt, hG⟩ := h env hcs t hF
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] x n v = evalWithPowers I P (Function.update env x v) g :=
    fun v => by simp [substitutedValueAtWithPowers]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun v => (hG Φ v).1, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv
    · simp only [hat]
      rw [← hd.map_nhds_eq hg']
      exact hH
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hd.hasDerivAt).const_mul c
    rw [← hFt] at this
    exact this.congr_of_eventuallyEq (.of_forall fun v => (hG Φ v).2)

/-- The affine chart preserves the radicand's principal domain at the mapped source point. -/
theorem affine_holds_complex (secondBinomial : Bool) :
    (affineDenominator secondBinomial).HoldsForAllExponents .complex := by
  change (affineDenominator secondBinomial).HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ _
  refine substitution_on_domain_of_local (r := affineDenominator secondBinomial)
    (x := "x") rfl (by cases secondBinomial <;> rfl) rfl rfl rfl rfl fun env hc t hF => ?_
  have hc0 : env "c" = 0 := by
    simpa [c, v, z, evalWithPowers, FieldInterpretation.complex] using (hc (.eq c (z 0)) (by simp [affineDenominator])).2.2
  have hb : env "b" ≠ 0 := by
    simpa [b, v, z, evalWithPowers, FieldInterpretation.complex] using (hc (.ne b (z 0)) (by simp [affineDenominator])).2.2
  refine ⟨1/env "b", env "b", .of_forall fun u => ?_, ?_, hb, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · simpa only [evaluated_coordinate] using hasStrictDerivAt_affine (env "a") (env "b") t
  · filter_upwards [hF] with u hu
    rw [evaluated_coordinate]
    have hNeg (n : ℤ) : (-1 : ℂ) = (n : ℂ) ↔ n = -1 := by
      norm_cast
      exact eq_comm
    have hbck := back_at_coordinate (a := env "a") (t := u) hb
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, z, v,
        rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, affineDenominator,
        FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, eval_int_two_pow,
        hbck, back, divE, sub, hc0, hb, Complex.cpow_natCast, Complex.cpow_neg_one] at hu ⊢ <;> simpa [hNeg] using hu
  · rw [evaluated_coordinate]
    cases secondBinomial <;>
      simp [affineParent, parent, affineResidual, atInverse, powE, squareExpr, mul, add, x, a, b, c, d, e, f, z, v,
        rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion,
        rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion,
        affineDenominator, evalWithPowers, FieldInterpretation.complex, evaluated_back env hb t, back_at_coordinate (a := env "a") (t := t) hb, back, divE, sub, hc0, Complex.cpow_natCast, Complex.cpow_neg_one, PowerExtension.complex] <;>
      field_simp [hb]
  · intro Φ u
    simp [affineDenominator, mul, divE, b, z, v, evalWithPowers, HasValueOffCuts, FieldInterpretation.complex, hb,
      assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
      Function.update_of_ne, coordinate, add, mul, a, x]


private def sample (form : Form) (s : String) : ℂ := match form with
  | .secondBinomial => if s = "a" then 2 else if s = "b" then Complex.I else if s = "e" then 0 else 1
  | _ => if s = "d" then 2 else if s = "e" then Complex.I else if s = "b" then 0 else 1


private theorem sample_conditions (form : Form) :
    ∀ s ∈ (asPrinted form).conditions, (CoverageReading.complex HeadInterpretation.none).condition (sample form) s := by
  cases form <;> norm_num [sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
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
    Function.update, assignmentWithIntegralValues, List.lookup]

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
  have hrU := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hU)
  have hrV := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hV)
  cases form <;> norm_num [hU, hV, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV, hrU, hrV, sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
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
    Function.update, assignmentWithIntegralValues, List.lookup]

/-- With the two polynomials `1+x²` and `2+i*x+x²`, interchanged for the
second-binomial row, the resultant is zero but the source is regular at zero. -/
theorem written_not_holds (form : Form) : ¬ (asPrinted form).HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted form)
    (by cases form <;> rfl) ?_ (sample form) 0 (sample_conditions form) ?_ ?_
  · intro i hi
    cases form <;> norm_num [sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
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
    Function.update, assignmentWithIntegralValues, List.lookup] at hi <;> rcases hi with rfl | rfl <;> rfl
  · cases form
    · exact sample_body .both
    · exact sample_body .firstBinomial
    · exact sample_body .secondBinomial
  · intro Φ h
    cases form <;> have hb := h.1.1.2 <;>
      norm_num [ComplexFunctions.sqrt, Complex.zero_cpow, sample, asPrinted, parent, writtenTests, disc, otherDisc, cross, negAC, squareExpr, diff,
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
    Function.update, assignmentWithIntegralValues, List.lookup] at hb

/-- The same witness makes the written source range inhabited for coverage. -/
theorem inhabited_written (form : Form) :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex [] ∧ (CoverageReading.complex E).SourceAt (asPrinted form) env t :=
  ⟨HeadInterpretation.none, sample form, 0, by simp [HeadInterpretation.Admits],
    sample_conditions form, sample_body form⟩

end OSR.Rubi.QuadraticAndRadicalWithoutResultant
