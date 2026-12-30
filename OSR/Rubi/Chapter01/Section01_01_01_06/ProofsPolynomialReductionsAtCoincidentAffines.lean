module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedRules001To007
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Vanishing affine determinants in reductions of polynomial-weighted products -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem constant_poly_sample {𝕜 : Type} [RCLike 𝕜] :
    Heads.IsPolynomialFunction (⟨fun _ => (1 : 𝕜), fun _ => True⟩ : PartialFunction 𝕜) := by
  exact ⟨1, fun _ => ⟨trivial, by simp⟩⟩

private def sample {𝕜 : Type} [RCLike 𝕜] (left : Bool) (s : String) : 𝕜 :=
  if s = "m" then -2 else if s = (if left then "e" else "c") then 2 else 1

private theorem neighborhood_real : ∀ᶠ x : ℝ in 𝓝 0, (0 < 1 + x) ∧ (0 < 2 + x) :=
  ((show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

private theorem neighborhood_complex : ∀ᶠ x : ℂ in 𝓝 0, (1 + x ∈ Complex.slitPlane) ∧ (2 + x ∈ Complex.slitPlane) :=
  ((show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    ((show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

/-- The written recurrence, with the release's polynomial and exponent selectors. -/
def rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p.m:5"
  shape := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.shape
  x := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.x
  body := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.body
  result := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.result
  integrals := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.integrals
  independent := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.independent
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.priority
  description := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.description
  provenance := Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p.m#5"

noncomputable def rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads

/-- Either coincident affine pair makes the literal prefactor undefined. -/
theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (h : env "b" * env "c" - env "a" * env "d" = 0 ∨ env "b" * env "e" - env "a" * env "f" = 0) :
    ¬ TermIsDefined I P env rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.result := by
  rcases h with h | h
  · have hz : env "b" * env "c" + -(env "a" * env "d") = 0 := by linear_combination h
    simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, TermIsDefined, exprValue, hz]
  · have hz : env "b" * env "e" + -(env "a" * env "f") = 0 := by linear_combination h
    simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, TermIsDefined, exprValue, hz]

private theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_real (left : Bool) :
    ¬ rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun _ => (1 : ℝ), fun _ => True⟩] []).2 constant_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample left) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction] at hu
      subst u
      rfl
    · cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, W, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, sample,
        PowerExtension.realWithHeads, PowerExtension.real, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      cases left <;> norm_num [r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .real := by
  exact rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_real true

private theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_complex (left : Bool) :
    ¬ rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun _ => (1 : ℂ), fun _ => True⟩] []).2 constant_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample left) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction] at hu
      subst u
      rfl
    · cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, W, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_complex] with x hx
      cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, sample,
        PowerExtension.complexWithHeads, PowerExtension.complex, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      cases left <;> norm_num [r, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  exact rubi01_01_01_06Rule005PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_complex true

/-- The written recurrence, with the release's polynomial and exponent selectors. -/
def rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p.m:6"
  shape := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.shape
  x := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.x
  body := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.body
  result := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.result
  integrals := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.integrals
  independent := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.independent
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.priority
  description := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.description
  provenance := Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p.m#6"

noncomputable def rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.heads

/-- Either coincident affine pair makes the literal prefactor undefined. -/
theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (h : env "b" * env "c" - env "a" * env "d" = 0 ∨ env "b" * env "e" - env "a" * env "f" = 0) :
    ¬ TermIsDefined I P env rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.result := by
  rcases h with h | h
  · have hz : env "b" * env "c" + -(env "a" * env "d") = 0 := by linear_combination h
    simp [rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, TermIsDefined, exprValue, hz]
  · have hz : env "b" * env "e" + -(env "a" * env "f") = 0 := by linear_combination h
    simp [rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, TermIsDefined, exprValue, hz]

private theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_real (left : Bool) :
    ¬ rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun _ => (1 : ℝ), fun _ => True⟩] []).2 constant_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample left) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction] at hu
      subst u
      rfl
    · cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, W, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, sample,
        PowerExtension.realWithHeads, PowerExtension.real, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      cases left <;> norm_num [r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .real := by
  exact rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_real true

private theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_complex (left : Bool) :
    ¬ rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun _ => (1 : ℂ), fun _ => True⟩] []).2 constant_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample left) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction] at hu
      subst u
      rfl
    · cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, W, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_complex] with x hx
      cases left <;> norm_num [I, P, r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, sample,
        PowerExtension.complexWithHeads, PowerExtension.complex, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      cases left <;> norm_num [r, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted, rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  exact rubi01_01_01_06Rule006PolynomialTimesThreeLinearPowersReductionAsPrinted_not_holds_chart_complex true

end OSR.Rubi
