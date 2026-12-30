module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedRules001To007AndUnreleasedRules006To008AndVersion4_16Rules004To005
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.UndefinedWrittenResult
import Std.Data.DHashMap.Internal.AssocList.Lemmas

@[expose] public section

/-! # Vanishing affine determinants in reductions of polynomial-weighted products -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cubic_poly_sample {𝕜 : Type} [RCLike 𝕜] :
    Heads.IsPolynomialFunction (⟨fun x => x ^ 3 + (1 : 𝕜), fun _ => True⟩ : PartialFunction 𝕜) := by
  exact ⟨Polynomial.X ^ 3 + 1, fun _ => ⟨trivial, by simp⟩⟩

private theorem cubic_poly_value {𝕜 : Type} [RCLike 𝕜] :
    Heads.polynomialOfFunction (fun x : 𝕜 => x ^ 3 + 1) = Polynomial.X ^ 3 + 1 :=
  Heads.polynomialOfFunction_eq (fun _ => by simp)

private theorem cubic_poly_ne_zero {𝕜 : Type} [RCLike 𝕜] : (Polynomial.X ^ 3 + 1 : Polynomial 𝕜) ≠ 0 := by
  intro h0
  have hv := congrArg (Polynomial.eval 0) h0
  simp at hv

private def sample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 := if s = "m" then -2 else 1

private theorem neighborhood_real : ∀ᶠ x : ℝ in 𝓝 0, (0 < 1 + x) ∧ (0 < 2 + x) :=
  ((show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

private theorem neighborhood_complex : ∀ᶠ x : ℂ in 𝓝 0, (1 + x ∈ Complex.slitPlane) ∧ (2 + x ∈ Complex.slitPlane) :=
  ((show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    ((show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

/-- The written recurrence, with the release's polynomial and exponent selectors. -/
def rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction with
    id := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n.m:6"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .gt (.int (-1)) (.var "m"),
      .or (.or (.int (.var "m")) (.nint (.var "n"))) (.ge (.var "n") (.int (-1))),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

noncomputable def rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads

/-- Either coincident affine pair makes the literal prefactor undefined. -/
theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (h : env "b" * env "c" - env "a" * env "d" = 0) :
    ¬ TermIsDefined I P env rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.result := by
  have hz : env "b" * env "c" + -(env "a" * env "d") = 0 := by linear_combination h
  simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, TermIsDefined, exprValue, hz]

private theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real :
    ¬ rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℝ), fun _ => True⟩] []).2 cubic_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      norm_num [I, P, r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.realWithHeads, PowerExtension.real, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  exact rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real

private theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex :
    ¬ rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℂ), fun _ => True⟩] []).2 cubic_poly_sample
  simp only [W, Heads.isPolynomial] at hpoly
  let r := rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, hpoly, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_complex] with x hx
      norm_num [I, P, r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.complexWithHeads, PowerExtension.complex, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  exact rubi01_01_01_05Rule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex

/-- The written recurrence, with the release's polynomial and exponent selectors. -/
def rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction with
    id := rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n:6"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .int (.var "m"),
      .gt (.int (-1)) (.var "m"),
      .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])) (.int 0)] }

noncomputable def rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads ++ [Heads.polynomialDegree, Heads.polynomialCoefficient]

/-- Either coincident affine pair makes the literal prefactor undefined. -/
theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (h : env "b" * env "c" - env "a" * env "d" = 0) :
    ¬ TermIsDefined I P env rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.result := by
  have hz : env "b" * env "c" + -(env "a" * env "d") = 0 := by linear_combination h
  simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, TermIsDefined, exprValue, hz]

private theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real :
    ¬ rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℝ), fun _ => True⟩] []).2 cubic_poly_sample
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hdeg : W.bind Heads.polynomialDegree.sym [fun x : ℝ => x ^ 3 + 1] [] = 3 :=
    (hx.1 [fun x => x ^ 3 + 1] []).trans (by simp [cubic_poly_value])
  have hdd := (hx.2 [⟨fun x => x ^ 3 + 1, fun _ => True⟩] []).2 ⟨cubic_poly_sample, by simpa only [cubic_poly_value] using cubic_poly_ne_zero⟩
  have hcd := coefficient_head_eq_polynomial_coeff hC cubic_poly_sample 3 (by norm_num : (3 : ℝ) = (3 : ℕ))
  have hcoeff : W.bind Heads.polynomialCoefficient.sym [fun x : ℝ => x ^ 3 + 1] [3] = 1 :=
    hcd.2.trans (by rw [cubic_poly_value]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
  have hcoeffD := hcd.1
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdeg hdd hcoeffD hcoeff
  let r := rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, evalBodiesAsFunctions, evalBodies, hpoly, hdeg, hdd, hcoeffD, hcoeff, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      norm_num [I, P, r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.realWithHeads, PowerExtension.real, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  exact rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real

private theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex :
    ¬ rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℂ), fun _ => True⟩] []).2 cubic_poly_sample
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hdeg : W.bind Heads.polynomialDegree.sym [fun x : ℂ => x ^ 3 + 1] [] = 3 :=
    (hx.1 [fun x => x ^ 3 + 1] []).trans (by simp [cubic_poly_value])
  have hdd := (hx.2 [⟨fun x => x ^ 3 + 1, fun _ => True⟩] []).2 ⟨cubic_poly_sample, by simpa only [cubic_poly_value] using cubic_poly_ne_zero⟩
  have hcd := coefficient_head_eq_polynomial_coeff hC cubic_poly_sample 3 (by norm_num : (3 : ℂ) = (3 : ℕ))
  have hcoeff : W.bind Heads.polynomialCoefficient.sym [fun x : ℂ => x ^ 3 + 1] [3] = 1 :=
    hcd.2.trans (by rw [cubic_poly_value]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
  have hcoeffD := hcd.1
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdeg hdd hcoeffD hcoeff
  let r := rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, evalBodiesAsFunctions, evalBodies, hpoly, hdeg, hdd, hcoeffD, hcoeff, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_complex] with x hx
      norm_num [I, P, r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.complexWithHeads, PowerExtension.complex, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  exact rubi01_01_01_05UnreleasedRule006PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex

/-- The written recurrence, with the release's polynomial and exponent selectors. -/
def rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction with
    id := rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n:7"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .gt (.int (-1)) (.var "m"),
      .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])) (.int 0)] }

noncomputable def rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads ++ [Heads.polynomialDegree, Heads.polynomialCoefficient]

/-- Either coincident affine pair makes the literal prefactor undefined. -/
theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (h : env "b" * env "c" - env "a" * env "d" = 0) :
    ¬ TermIsDefined I P env rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.result := by
  have hz : env "b" * env "c" + -(env "a" * env "d") = 0 := by linear_combination h
  simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, TermIsDefined, exprValue, hz]

private theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real :
    ¬ rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℝ), fun _ => True⟩] []).2 cubic_poly_sample
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hdeg : W.bind Heads.polynomialDegree.sym [fun x : ℝ => x ^ 3 + 1] [] = 3 :=
    (hx.1 [fun x => x ^ 3 + 1] []).trans (by simp [cubic_poly_value])
  have hdd := (hx.2 [⟨fun x => x ^ 3 + 1, fun _ => True⟩] []).2 ⟨cubic_poly_sample, by simpa only [cubic_poly_value] using cubic_poly_ne_zero⟩
  have hcd := coefficient_head_eq_polynomial_coeff hC cubic_poly_sample 3 (by norm_num : (3 : ℝ) = (3 : ℕ))
  have hcoeff : W.bind Heads.polynomialCoefficient.sym [fun x : ℝ => x ^ 3 + 1] [3] = 1 :=
    hcd.2.trans (by rw [cubic_poly_value]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
  have hcoeffD := hcd.1
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdeg hdd hcoeffD hcoeff
  let r := rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, evalBodiesAsFunctions, evalBodies, hpoly, hdeg, hdd, hcoeffD, hcoeff, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      norm_num [I, P, r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.realWithHeads, PowerExtension.real, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  exact rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_real

private theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex :
    ¬ rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsOffAllCutsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, he⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 3 + 1, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads := he
  have hp := (hW Heads.isPolynomial (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 3 + (1 : ℂ), fun _ => True⟩] []).2 cubic_poly_sample
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction.heads]) _ rfl)
  have hdeg : W.bind Heads.polynomialDegree.sym [fun x : ℂ => x ^ 3 + 1] [] = 3 :=
    (hx.1 [fun x => x ^ 3 + 1] []).trans (by simp [cubic_poly_value])
  have hdd := (hx.2 [⟨fun x => x ^ 3 + 1, fun _ => True⟩] []).2 ⟨cubic_poly_sample, by simpa only [cubic_poly_value] using cubic_poly_ne_zero⟩
  have hcd := coefficient_head_eq_polynomial_coeff hC cubic_poly_sample 3 (by norm_num : (3 : ℂ) = (3 : ℕ))
  have hcoeff : W.bind Heads.polynomialCoefficient.sym [fun x : ℂ => x ^ 3 + 1] [3] = 1 :=
    hcd.2.trans (by rw [cubic_poly_value]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one])
  have hcoeffD := hcd.1
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdeg hdd hcoeffD hcoeff
  let r := rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ sample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction] at hu
      subst u
      rfl
    · norm_num [I, P, r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, W, List.head!, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, evalBodiesAsFunctions, evalBodies, hpoly, hdeg, hdd, hcoeffD, hcoeff, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_complex] with x hx
      norm_num [I, P, r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, Function.update, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, List.head!, sample,
        PowerExtension.complexWithHeads, PowerExtension.complex, hx.1, hx.2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_undefined_at_coincidence I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReduction, assignmentWithIntegralValues, Function.update, sample]
  exact hz (h.2 W hW)

/-- At `x = 0`, one affine pair coincides and the written prefactor has a zero divisor. -/
theorem rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  exact rubi01_01_01_05UnreleasedRule007PolynomialTimesTwoLinearPowersReductionAsPrinted_not_holds_chart_complex

end OSR.Rubi
