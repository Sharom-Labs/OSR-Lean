module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Vanishing determinants in the written three-quadratic reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The release recurrence with its written coefficients and numerical selectors. -/
def rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion with
    id := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:16"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
      .gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 2] with x ⟨_, h1, h2⟩
    real_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, h1, h2, h1.ne', h2.ne', Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_bases_near_one 2] with x ⟨_, h1, h2⟩
    complex_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h1, h2, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h1), (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h2)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The release recurrence with its written coefficients and numerical selectors. -/
def rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with
    id := rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:25"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int 2))) (.var "f"))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int 2))))))]
    conditions := [.gt (.int (-1)) (.var "q"),
      .gt (.var "r") (.int 1),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "q" then -2 else if s = "r" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 2] with x ⟨_, h1, h2⟩
    real_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, h1, h2, h1.ne', h2.ne', Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "q" then -2 else if s = "r" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_bases_near_one 2] with x ⟨_, h1, h2⟩
    complex_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h1, h2, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h1), (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h2)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The release recurrence with its written coefficients and numerical selectors. -/
def rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with
    id := rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:27"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))))]
    conditions := [.gt (.int (-1)) (.var "q"),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "r") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "q" then -2 else if s = "r" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 2] with x ⟨_, h1, h2⟩
    real_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, h1, h2, h1.ne', h2.ne', Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- At `x = 1`, the source is regular, but the written result divides by a zero determinant. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "q" then -2 else if s = "r" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_bases_near_one 2] with x ⟨_, h1, h2⟩
    complex_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h1, h2, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h1), (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h2)]
  · intro Φ
    complex_defined [r, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The release recurrence with its written coefficients and numerical selectors. -/
def rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction with
    id := rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:30"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))), ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- Either collision makes the printed result undefined. -/
private theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_fails_real (first : Bool) :
    ¬ rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun s => if s = (if first then "e" else "c") then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · cases first <;> real_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 2] with x ⟨_, h1, h2⟩
    cases first <;> real_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, h1, h2, h1.ne', h2.ne', Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2]
  · intro Φ
    cases first <;> real_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- The written result has no value although both source roots are regular near `x = 1`. -/
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_fails_real true

/-- Either collision makes the printed result undefined. -/
private theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_fails_complex (first : Bool) :
    ¬ rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun s => if s = (if first then "e" else "c") then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · cases first <;> complex_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_bases_near_one 2] with x ⟨_, h1, h2⟩
    cases first <;> complex_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h1, h2, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h1), (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero h2)]
  · intro Φ
    cases first <;> complex_defined [r, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted, rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReduction, env, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- The written result has no value although both source roots are regular near `x = 1`. -/
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionAsPrinted_fails_complex true

end OSR.Rubi
