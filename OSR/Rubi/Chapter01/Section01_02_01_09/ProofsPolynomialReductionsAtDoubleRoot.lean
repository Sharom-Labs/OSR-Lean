module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules001To020
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.UndefinedWrittenResult
import Std.Data.DHashMap.Internal.AssocList.Lemmas

@[expose] public section
noncomputable section

/-! # Polynomial-weighted reductions that divide by a vanishing discriminant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def doubleRootSample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "b" ∨ s = "d" then 2 else if s = "p" then -2 else if s = "q" then 1/2 else 1

private theorem half_ne_int {𝕜 : Type} [RCLike 𝕜] (n : ℤ) : (1/2 : 𝕜) ≠ n := by
  intro h
  have hz : (1 : 𝕜) = ((n*2 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * h
  have hz' : (1 : ℤ) = n*2 := by exact_mod_cast hz
  omega

private theorem poly_sample {𝕜 : Type} [RCLike 𝕜] :
    Heads.IsPolynomialFunction (⟨fun x => x ^ 2, fun _ => True⟩ : PartialFunction 𝕜) := by
  exact ⟨Polynomial.X ^ 2, fun _ => ⟨trivial, by simp⟩⟩

private theorem poly_sample_value {𝕜 : Type} [RCLike 𝕜] :
    Heads.polynomialOfFunction (fun x : 𝕜 => x ^ 2) = Polynomial.X ^ 2 :=
  Heads.polynomialOfFunction_eq (fun _ => by simp)

private theorem sample_real (even : Bool) :
    ∀ᶠ x : ℝ in 𝓝 0, (0 < 1 + 2*x + x^2) ∧ (0 < 2 + (if even then 0 else x) + x^2) := by
  have h1 : ContinuousAt (fun x : ℝ => 1 + 2*x + x^2) 0 := by fun_prop
  have h2 : ContinuousAt (fun x : ℝ => 2 + (if even then 0 else x) + x^2) 0 := by
    cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact (h1.eventually (lt_mem_nhds (by norm_num))).and (h2.eventually (lt_mem_nhds (by cases even <;> norm_num)))

private theorem sample_complex (even : Bool) :
    ∀ᶠ x : ℂ in 𝓝 0, (1 + 2*x + x^2 ∈ Complex.slitPlane) ∧
      (2 + (if even then 0 else x) + x^2 ∈ Complex.slitPlane) := by
  have h1 : ContinuousAt (fun x : ℂ => 1 + 2*x + x^2) 0 := by fun_prop
  have h2 : ContinuousAt (fun x : ℂ => 2 + (if even then 0 else x) + x^2) 0 := by
    cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact (h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    (h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by cases even <;> norm_num [Complex.mem_slitPlane_iff])))

/-- Use the release selectors without the discriminant guard. -/
def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction with
    id := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q.m:10"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))))) (.int 0),
      .or (.or (.int (.var "p")) (.nint (.var "q"))) (.ge (.var "q") (.int (-1))),
      .or (.nint (.var "q")) (.ge (.int 0) (.var "q")),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "q") (.int 0)] }

/-- Polynomial heads used in the written result and selectors. -/
def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads

/-- The written result is undefined at every point when the discriminant vanishes. -/
theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_result_undefined_at_double_root
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (hd : env "b" ^ 2 - 4 * env "a" * env "c" = 0) :
    ¬ TermIsDefined I P env rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.result := by
  have hz : env "b" ^ (2 : ℕ) + -(4 * env "a" * env "c") = 0 := by
    linear_combination hd
  simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, TermIsDefined, exprValue, zpow_ofNat, hz]

/-- At `x = 0`, both powered bases are regular, but the written result divides by the zero discriminant of `(1+x)^2`. -/
theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads := hE
  have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℝ))
  have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
    exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
  have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
    (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
  have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
  let K := PowerDerivativeLaws.realWithHeads W
  let r := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ doubleRootSample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction] at hu
      subst u; rfl
    · norm_num [I, P, r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, doubleRootSample, W, K.pow_two, hpoly, hdegree, hdd, hcc, hcd, List.head!,
        intValue?_eq_some_iff, half_ne_int]
    · filter_upwards [sample_real false] with x hx
      have h1 := hx.1
      have h2 := hx.2
      norm_num at h1 h2
      norm_num [I, P, r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, Function.update, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, doubleRootSample, List.head!, K.pow_two,
        PowerExtension.realWithHeads, PowerExtension.real, h1, h2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_result_undefined_at_double_root I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, assignmentWithIntegralValues, Function.update, doubleRootSample]
  exact hz (h.2 W hW)

/-- At `x = 0`, both powered bases are regular, but the written result divides by the zero discriminant of `(1+x)^2`. -/
theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads := hE
  have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℂ))
  have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
  have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
    exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
  have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
    (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
  have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
  let K := PowerDerivativeLaws.complexWithHeads W
  let r := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ doubleRootSample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction] at hu
      subst u; rfl
    · norm_num [I, P, r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, doubleRootSample, W, K.pow_two, hpoly, hdegree, hdd, hcc, hcd, List.head!,
        intValue?_eq_some_iff, half_ne_int]
    · filter_upwards [sample_complex false] with x hx
      have h1 := hx.1
      have h2 := hx.2
      norm_num at h1 h2
      norm_num [I, P, r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, Function.update, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, doubleRootSample, List.head!, K.pow_two,
        PowerExtension.complexWithHeads, PowerExtension.complex, h1, h2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_result_undefined_at_double_root I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, assignmentWithIntegralValues, Function.update, doubleRootSample]
  exact hz (h.2 W hW)

/-- Use the release selectors without the discriminant guard. -/
def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q.m:12"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 2))) (.int 0),
      .or (.or (.int (.var "p")) (.nint (.var "q"))) (.ge (.var "q") (.int (-1))),
      .or (.nint (.var "q")) (.ge (.int 0) (.var "q")),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "q") (.int 0)] }

/-- Polynomial heads used in the written result and selectors. -/
def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads

/-- The written result is undefined at every point when the discriminant vanishes. -/
theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_result_undefined_at_double_root
    {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (env : String → 𝕜)
    (hd : env "b" ^ 2 - 4 * env "a" * env "c" = 0) :
    ¬ TermIsDefined I P env rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.result := by
  have hz : env "b" ^ (2 : ℕ) + -(4 * env "a" * env "c") = 0 := by
    linear_combination hd
  simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, TermIsDefined, exprValue, zpow_ofNat, hz]

/-- At `x = 0`, both powered bases are regular, but the written result divides by the zero discriminant of `(1+x)^2`. -/
theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.real rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads := hE
  have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℝ))
  have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
    exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
  have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
    (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
  have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
  let K := PowerDerivativeLaws.realWithHeads W
  let r := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let I := FieldInterpretation.real.withHeadInterpretation W
  let P := PowerExtension.realWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ doubleRootSample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction] at hu
      subst u; rfl
    · norm_num [I, P, r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, doubleRootSample, W, K.pow_two, hpoly, hdegree, hdd, hcc, hcd, List.head!,
        intValue?_eq_some_iff, half_ne_int]
    · filter_upwards [sample_real true] with x hx
      have h1 := hx.1
      have h2 := hx.2
      norm_num at h1 h2
      norm_num [I, P, r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, Function.update, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, W, doubleRootSample, List.head!, K.pow_two,
        PowerExtension.realWithHeads, PowerExtension.real, h1, h2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_result_undefined_at_double_root I P _ ?_ <|
        ((InterpretationLaws.realWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, assignmentWithIntegralValues, Function.update, doubleRootSample]
  exact hz (h.2 W hW)

/-- At `x = 0`, both powered bases are regular, but the written result divides by the zero discriminant of `(1+x)^2`. -/
theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
  have hW : W.Admits HeadSemantics.complex rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads := hE
  have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℂ))
  have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
  have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
  have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
    exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
  have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
    (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
  have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
  simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
  let K := PowerDerivativeLaws.complexWithHeads W
  let r := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let I := FieldInterpretation.complex.withHeadInterpretation W
  let P := PowerExtension.complexWithHeads W
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ doubleRootSample 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction] at hu
      subst u; rfl
    · norm_num [I, P, r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
        DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, doubleRootSample, W, K.pow_two, hpoly, hdegree, hdd, hcc, hcd, List.head!,
        intValue?_eq_some_iff, half_ne_int]
    · filter_upwards [sample_complex true] with x hx
      have h1 := hx.1
      have h2 := hx.2
      norm_num at h1 h2
      norm_num [I, P, r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, Function.update, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, W, doubleRootSample, List.head!, K.pow_two,
        PowerExtension.complexWithHeads, PowerExtension.complex, h1, h2, Complex.slitPlane_ne_zero]
    · intro Φ hG
      refine rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_result_undefined_at_double_root I P _ ?_ <|
        ((InterpretationLaws.complexWithHeads W).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      norm_num [r, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, assignmentWithIntegralValues, Function.update, doubleRootSample]
  exact hz (h.2 W hW)

end OSR.Rubi
