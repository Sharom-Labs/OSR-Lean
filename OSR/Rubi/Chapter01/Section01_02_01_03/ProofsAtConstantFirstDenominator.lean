module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtProportionalAffineFactors
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfPowersAtProportionalAffineFactors
public import OSR.Toolkit.ConstantAffinePower
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Zero first slope in affine-denominator expansions

A stationary denominator factor leaves the integral as a constant inverse.
The source itself supplies the required definedness and nonzero value.
-/

namespace OSR.Rubi

namespace StationaryFirstDenominator

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.StationaryDenominator

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev firstAffine := add (v "d") (mul (v "e") (v "x"))
abbrev secondAffine := add (v "f") (mul (v "g") (v "x"))
abbrev quadratic := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (z 2)))
abbrev sqrt (F : Expr) := Expr.app2 .root F (z 2)
abbrev order := mul (z 3) (inv (z 2))

private theorem first_affine_three_halves {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} :
    Transport (I := I) (P := P) [.eq (v "e") (z 0)] (.pow firstAffine order) (.pow (v "d") order) := by
  constructor
  · intro env he x hd
    have he : env "e" = 0 := by
      simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using he
    simp [TermIsDefined, exprValue, Function.update, he] at hd ⊢
    exact hd
  · intro env _ x
    simp [exprValue, Function.update]

end StationaryFirstDenominator

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.StationaryDenominator StationaryFirstDenominator

/-- Take the stationary first factor out of the written inverse. -/
def rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator : CalculusRule :=
  { rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion with
    id := "integration.rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator"
    result := mul (inv (v "d")) (v "I1")
    integrals := [("I1", mul (.pow quadratic (v "p")) (inv secondAffine))]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator_holds_real :
    rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator.HoldsForAllExponents .real :=
  pull_product_inverse InterpretationLaws.real first_affine (by decide)

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator_holds_complex :
    rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  pull_product_inverse InterpretationLaws.complex first_affine (by decide)

/-- Take the stationary first factor out of the written inverse. -/
def rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator : CalculusRule :=
  { rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion with
    id := "integration.rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator"
    result := mul (inv (.pow (v "d") order)) (v "I1")
    integrals := [("I1", mul (z 1) (inv (mul (sqrt secondAffine) (sqrt quadratic))))]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator_holds_real :
    rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator.HoldsForAllExponents .real :=
  pull_left_associated_inverse InterpretationLaws.real StationaryFirstDenominator.first_affine_three_halves (by decide)

theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator_holds_complex :
    rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  pull_left_associated_inverse InterpretationLaws.complex StationaryFirstDenominator.first_affine_three_halves (by decide)

/-- Take the stationary first factor out of the written inverse. -/
def rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator : CalculusRule :=
  { rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := "integration.rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator"
    result := mul (inv (v "d")) (v "I1")
    integrals := [("I1", mul (.pow secondAffine (v "n")) (.pow quadratic (v "p")))]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator_holds_real :
    rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator.HoldsForAllExponents .real :=
  pull_inverse InterpretationLaws.real first_affine (by decide)

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator_holds_complex :
    rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  pull_inverse InterpretationLaws.complex first_affine (by decide)

open OSR.FractionalPower.RealCounterexample Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 3 * v + 2 * v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 3 * v + 2 * v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- The release formula with exactly its printed selectors. -/
def rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion with
    id := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.id ++ "AsWritten"
    conditions := [.rat (.var "p"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0)] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "e" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, fun k hk => odd_half_ne_int 1 (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "e" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env]
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env]

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten [] [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] .real := by
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env] at ⊢
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_real, affine_real] with u hv hl
    read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, hv, hl, hv.ne', hl.ne', (Real.sqrt_pos.2 hv).ne', (Real.sqrt_pos.2 hl).ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, hdet, he] at ⊢
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, hdet, he] at ⊢

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten [] [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion] .complex := by
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env] at ⊢
    exact ⟨⟨(1 / 2 : ℚ), by norm_num⟩, odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with u hv hl
    read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAsWritten, rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors, hdet, he] at ⊢
    · refine ⟨rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, hdet, he] at ⊢

/-- The release formula with exactly its printed selectors. -/
def rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion with
    id := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.id ++ "AsWritten"
    conditions := [] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten
  let env : String → ℝ := fun s => if s = "e" ∨ s = "g" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten
  let env : String → ℂ := fun s => if s = "e" ∨ s = "g" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env]

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten [] [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] .real := by
  let env : String → ℝ := fun s => if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env] at ⊢
  · filter_upwards [sample_real, affine_real] with u hv hl
    read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, hv, hl, hv.ne', hl.ne', (Real.sqrt_pos.2 hv).ne', (Real.sqrt_pos.2 hl).ne'] at ⊢
    exact ⟨⟨hl.le, hv.le⟩, Or.inl (Real.rpow_pos_of_pos hl _).ne'⟩
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, hdet, he] at ⊢
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, hdet, he] at ⊢

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten [] [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env] at ⊢
  · filter_upwards [sample_complex, affine_complex] with u hv hl
    read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAsWritten, rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansionAtProportionalFactors, hdet, he] at ⊢
    · refine ⟨rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule104OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, hdet, he] at ⊢

/-- The release formula with exactly its printed selectors. -/
def rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten : CalculusRule :=
  {rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AsWritten"
    conditions := [.nint (.var "n"),
      .nint (.var "p"),
      .gt (.var "p") (.int 0),
      .gt (.int (-1)) (.var "n")] }

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "e" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
    exact ⟨fun k hk => odd_half_ne_int (-3) (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk), fun k hk => odd_half_ne_int 1 (by decide) (by norm_num) k ((intValue?_eq_some_iff _ _).1 hk)⟩
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The regular source around `0` does not remove the zero affine determinant in the written result. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "e" then 0 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env]
    exact ⟨odd_half_ne_int (-3) (by decide) (by norm_num), odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env]

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten [] [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] .real := by
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env] at ⊢
    exact ⟨odd_half_ne_int (-3) (by decide) (by norm_num), odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_real, affine_real] with u hv hl
    read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, hl, hv.ne', hl.ne', (Real.sqrt_pos.2 hv).ne', (Real.sqrt_pos.2 hl).ne'] at ⊢
  · intro E _ env t ht
    have hn' := ht.1 (.gt (.int (-1)) (.var "n")) (by simp [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten])
    read_chart [Int.cast_neg] at hn'
    have hn : env "n" ≠ 0 := by
      intro h
      norm_num [h] at hn'
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, hdet, he, hn] at ⊢
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, hdet, he] at ⊢

/-- The stationary, proportional, and nonproportional charts cover the literal source. -/
theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten [] [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion] .complex := by
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "n" then -(3 / 2) else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env] at ⊢
    exact ⟨odd_half_ne_int (-3) (by decide) (by norm_num), odd_half_ne_int 1 (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with u hv hl
    read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl, complex_sqrt_eq_zero] at ⊢
  · intro E _ env t ht
    have hn' := ht.1 (.gt (.int (-1)) (.var "n")) (by simp [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten])
    read_chart [Int.cast_neg] at hn'
    have hn : env "n" ≠ 0 := by
      intro h
      norm_num [h] at hn'
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtConstantFirstDenominator, he] at ⊢
    by_cases hdet : env "d" * env "g" + -(env "e" * env "f") = 0
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors, hdet, he, hn] at ⊢
    · refine ⟨rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, hdet, he] at ⊢

end OSR.Rubi
