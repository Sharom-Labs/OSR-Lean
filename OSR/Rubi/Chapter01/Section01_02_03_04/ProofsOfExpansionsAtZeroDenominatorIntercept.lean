module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Vanishing divisors in written reductions

The source stays regular on a neighborhood of the witness.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem base_0_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v :=
  (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_0_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_1_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_1_complex : ∀ᶠ v in 𝓝 (1 : ℂ), v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_2_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_2_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

private theorem base_3_real : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < 1 + v + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))

private theorem base_3_complex : ∀ᶠ v in 𝓝 (1 : ℂ), 1 + v + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v + v ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:62"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "p") (.int 0),
      .gt (.app2 .mul (.int (-1)) (.var "n")) (.var "m"),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real, base_3_real] with v h0 h1 h2 h3
    real_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne', h3, h3.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex, base_3_complex] with v h0 h1 h2 h3
    complex_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2, h3, Complex.slitPlane_ne_zero h3]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env]

/-- The written formula and its original mathematical selectors. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:63"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "p") (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.var "f") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "e") (.int 0)] }

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [base_0_real, base_1_real, base_2_real, base_3_real] with v h0 h1 h2 h3
    real_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, Function.update, h0, h0.ne', h1, h1.ne', h2, h2.ne', h3, h3.ne']
  · intro Φ
    real_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- At `1` the source is regular but the written result divides by zero. -/
theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env]
  · filter_upwards [base_0_complex, base_1_complex, base_2_complex, base_3_complex] with v h0 h1 h2 h3
    complex_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env, Function.update, h0, Complex.slitPlane_ne_zero h0, h1, Complex.slitPlane_ne_zero h1, h2, Complex.slitPlane_ne_zero h2, h3, Complex.slitPlane_ne_zero h3]
  · intro Φ
    complex_defined [r, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAsPrinted, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, env]

/-- Absorb the monomial denominator into the original scaled power by an integer shift. -/
def rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  {rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := .app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
    conditions := [.eq (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .int (.var "n")] }

private theorem binomial_shift {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.conditions
      rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.body rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.result rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.integrals := by
  let K := L.pow
  intro env hcs t hF
  simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨hd, he, hf, k, hk⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  simp only [hd, zero_add, hn, K.pow_int] at hF ⊢
  have hshift : env "m" + -(k : 𝕜) = env "m" + ↑(-k) := by push_cast; rfl
  have hM := hF.1.1.mono fun _ hv => K.defined_of_eq_add_int (-k) hv hshift
  have hx := K.ne_zero _ _ hF.1.1.self_of_nhds
  have hpF := zpow_ne_zero k hf
  have hpX : t ^ k ≠ 0 := zpow_ne_zero k (right_ne_zero_of_mul hx)
  refine ⟨⟨hM, hF.1.2⟩, fun Φ hΦ => ⟨⟨K.int_defined _ _ hf, Or.inl he⟩, ?_⟩⟩
  refine (hΦ.const_mul _).congr_deriv ?_
  rw [K.pow_eq_pow_mul_zpow (-k) hx hshift, zpow_neg, mul_zpow, mul_inv_rev]
  field_simp [he, hpF, hpX]

theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  binomial_shift
    FieldInterpretation.real PowerExtension.real InterpretationLaws.real

theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| binomial_shift
    FieldInterpretation.complex PowerExtension.complex InterpretationLaws.complex

/-- Absorb the monomial denominator into the original scaled power by an integer shift. -/
def rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept : CalculusRule :=
  {rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion with
    id := rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion.id ++ "AtZeroDenominatorIntercept"
    result := .app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))
      (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
    conditions := [.eq (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .int (.var "n")] }

private theorem trinomial_shift {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.conditions
      rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.body rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.result rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.integrals := by
  let K := L.pow
  intro env hcs t hF
  simp [rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨hd, he, hf, k, hk⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  simp only [hd, zero_add, hn, K.pow_int] at hF ⊢
  have hshift : env "m" + -(k : 𝕜) = env "m" + ↑(-k) := by push_cast; rfl
  have hM := hF.1.1.mono fun _ hv => K.defined_of_eq_add_int (-k) hv hshift
  have hx := K.ne_zero _ _ hF.1.1.self_of_nhds
  have hpF := zpow_ne_zero k hf
  have hpX : t ^ k ≠ 0 := zpow_ne_zero k (right_ne_zero_of_mul hx)
  refine ⟨⟨hM, hF.1.2⟩, fun Φ hΦ => ⟨⟨K.int_defined _ _ hf, Or.inl he⟩, ?_⟩⟩
  refine (hΦ.const_mul _).congr_deriv ?_
  rw [K.pow_eq_pow_mul_zpow (-k) hx hshift, zpow_neg, mul_zpow, mul_inv_rev]
  field_simp [he, hpF, hpX]

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept_holds_real :
    rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .real :=
  trinomial_shift
    FieldInterpretation.real PowerExtension.real InterpretationLaws.real

theorem rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept_holds_complex :
    rubi01_02_03_04Rule067XPowerTimesTrinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| trinomial_shift
    FieldInterpretation.complex PowerExtension.complex InterpretationLaws.complex

end OSR.Rubi
