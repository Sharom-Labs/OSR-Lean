module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Resonant orders in a shared-root reduction

The orders `m = 5/2`, `n = -1/2`, `p = -3/2` make the written
order divisor zero even though the shared-root source is regular near `0`.
At this resonance the two order equations and `n ≥ -1` exclude `m = -1`.
The product rule can therefore raise `m` instead, without any change to the source.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

/-- The written reduction with its release selectors and no nonresonance guard. -/
def rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:36"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .ge (.var "n") (.int (-1)),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The original selectors permit `n + p + 2 = 0` while all source bases are regular near zero. -/
theorem rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 5 / 2 else if s = "n" then -(1 / 2)
    else if s = "p" then -(3 / 2) else if s = "a" then 3 else if s = "b" then 2 else if s = "c" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (-3) (by decide) (by norm_num)
  · have cq : ContinuousAt (fun v : ℝ => 3 + 2 * v + -v ^ 2) 0 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 0 := by fun_prop
    have hq : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 3 + 2 * v + -v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hq, affine_real, hv] with v hq hu hv
    real_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env, Function.update, hq, hu, hv, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The original selectors permit `n + p + 2 = 0` while all source bases are regular near zero. -/
theorem rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 5 / 2 else if s = "n" then -(1 / 2)
    else if s = "p" then -(3 / 2) else if s = "a" then 3 else if s = "b" then 2 else if s = "c" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env]
    exact odd_half_ne_int (-3) (by decide) (by norm_num)
  · have cq : ContinuousAt (fun v : ℂ => 3 + 2 * v + -v ^ 2) 0 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 0 := by fun_prop
    have hq : ∀ᶠ v in 𝓝 (0 : ℂ), (3 + 2 * v + -v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + v ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hq, affine_complex, hv] with v hq hu hv
    complex_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env, hq, hu, hv, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, env]

/-- The written reduction with its release selectors and no nonresonance guard. -/
def rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:37"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
      .ge (.var "n") (.int (-1)),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- The original selectors permit `n + p + 2 = 0` while all source bases are regular near zero. -/
theorem rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 5 / 2 else if s = "n" then -(1 / 2)
    else if s = "p" then -(3 / 2) else if s = "a" then 1 else if s = "c" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
    exact odd_half_ne_int (-3) (by decide) (by norm_num)
  · have cq : ContinuousAt (fun v : ℝ => 1 + -v ^ 2) 0 := by fun_prop
    have cv : ContinuousAt (fun v : ℝ => 2 + v) 0 := by fun_prop
    have hq : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + -v ^ 2 := cq.eventually (lt_mem_nhds (by norm_num))
    have hv : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 2 + v := cv.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hq, affine_real, hv] with v hq hu hv
    real_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, Function.update, hq, hu, hv, hu.ne', hv.ne', hq.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- The original selectors permit `n + p + 2 = 0` while all source bases are regular near zero. -/
theorem rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 5 / 2 else if s = "n" then -(1 / 2)
    else if s = "p" then -(3 / 2) else if s = "a" then 1 else if s = "c" then -1 else if s = "f" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
    exact odd_half_ne_int (-3) (by decide) (by norm_num)
  · have cq : ContinuousAt (fun v : ℂ => 1 + -v ^ 2) 0 := by fun_prop
    have cv : ContinuousAt (fun v : ℂ => 2 + v) 0 := by fun_prop
    have hq : ∀ᶠ v in 𝓝 (0 : ℂ), (1 + -v ^ 2) ∈ Complex.slitPlane := cq.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hv : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + v ∈ Complex.slitPlane := cv.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hq, affine_complex, hv] with v hq hu hv
    complex_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hq, hu, hv, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hv]
  · intro Φ
    complex_defined [r, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]

/-- At the resonant pair order, raise the first affine exponent by the product rule. -/
def rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AtResonantPairOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:36"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "p") (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))))]
    conditions := [.ne (.var "e") (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (-1))) (.int 0), .eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0), .ge (.var "n") (.int (-1))] }

private theorem apply_resonant_trinomial_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hbad : ¬ I.lt (-1) (-4)) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.conditions rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.body rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.result rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder, rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, ho, hr, hn⟩ := hcs
  have hm : m + 1 ≠ 0 := by
    intro hm
    have h4 : n = -4 := by linear_combination hr - ho + hm
    rw [h4] at hn
    exact hn.elim hbad (by norm_num)
  obtain ⟨⟨hU, hV⟩, hQ⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  have hP := hQ.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have hu := K.hasDerivAt_comp (f := fun v => d + e * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have hv := K.hasDerivAt_comp (f := fun v => f + g * v) hV.self_of_nhds
    (((hasDerivAt_id' t).const_mul g).const_add f)
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add (((hasDerivAt_id' t).pow 2).const_mul c) using 1; ring
  have hw := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds hq
  have H := ((((hu.mul hv).mul hw).add ((h₁.const_mul (g * n)).const_mul (-1))).add
    ((h₂.const_mul p).const_mul (-1))).const_mul (e * (m + 1))⁻¹
  convert H using 1
  · ext v
    simp [Pi.mul_apply, Pi.add_apply]
  · simp only [sub_eq_add_neg, neg_one_mul, Pi.mul_apply]
    field_simp [he, hm]
    ring_nf

theorem rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder_holds_real :
    rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.HoldsForAllExponents .real :=
  apply_resonant_trinomial_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (by norm_num [FieldInterpretation.real])

theorem rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder_holds_complex :
    rubi01_02_01_04Version4_16Rule036TwoLinearPowersTimesQuadraticPowerReductionAtResonantPairOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_resonant_trinomial_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (by norm_num [FieldInterpretation.complex])

/-- At the resonant pair order, raise the first affine exponent by the product rule. -/
def rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtResonantPairOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:37"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "g") (.var "n")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "p") (.var "I2")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1))))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))))]
    conditions := [.ne (.var "e") (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (-1))) (.int 0), .eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0), .ge (.var "n") (.int (-1))] }

private theorem apply_resonant_binomial_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hbad : ¬ I.lt (-1) (-4)) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.conditions rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.body rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.result rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder, rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, ho, hr, hn⟩ := hcs
  have hm : m + 1 ≠ 0 := by
    intro hm
    have h4 : n = -4 := by linear_combination hr - ho + hm
    rw [h4] at hn
    exact hn.elim hbad (by norm_num)
  obtain ⟨⟨hU, hV⟩, hQ⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  have hP := hQ.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have hu := K.hasDerivAt_comp (f := fun v => d + e * v) hM.self_of_nhds
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have hv := K.hasDerivAt_comp (f := fun v => f + g * v) hV.self_of_nhds
    (((hasDerivAt_id' t).const_mul g).const_add f)
  have hq : HasDerivAt (fun v => a + c * v ^ 2) (2 * c * t) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul c).const_add a) using 1; ring
  have hw := K.hasDerivAt_comp (f := fun v => a + c * v ^ 2) hQ.self_of_nhds hq
  have H := ((((hu.mul hv).mul hw).add ((h₁.const_mul (g * n)).const_mul (-1))).add
    ((h₂.const_mul p).const_mul (-1))).const_mul (e * (m + 1))⁻¹
  convert H using 1
  · ext v
    simp [Pi.mul_apply, Pi.add_apply]
  · simp only [sub_eq_add_neg, neg_one_mul, Pi.mul_apply]
    field_simp [he, hm]
    ring_nf

theorem rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder_holds_real :
    rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.HoldsForAllExponents .real :=
  apply_resonant_binomial_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (by norm_num [FieldInterpretation.real])

theorem rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder_holds_complex :
    rubi01_02_01_04Version4_16Rule037TwoLinearPowersTimesQuadraticBinomialPowerReductionAtResonantPairOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_resonant_binomial_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (by norm_num [FieldInterpretation.complex])

end OSR.Rubi
