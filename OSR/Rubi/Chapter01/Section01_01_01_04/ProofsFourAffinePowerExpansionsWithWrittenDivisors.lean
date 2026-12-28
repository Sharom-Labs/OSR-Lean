module

public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules015To019OfLinearByExpansion
public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules013To015OfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules028To042
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Affine-power expansions with their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The expansion with only the necessary tests for its written terms. -/
def rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Rule043FourLinearPowersExpansion with
  id := "integration.rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:43"
  conditions := [.ne (.var "b") (.int 0)] }

/-- The expansion with only the necessary tests for its written terms. -/
def rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansion with
  id := "integration.rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:41"
  conditions := [.ne (.var "b") (.int 0)] }

private theorem rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.conditions rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.body rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.result rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors, rubi01_01_01_04Rule043FourLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  have H1 := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp2 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g + h * x) (e := q + -1 * 1)
    (r := P.pow (g + h * x) q * (g + h * x)⁻¹) 1 (-1) H11 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨⟨⟨hp2.1, H9⟩, H10⟩, hp3.1⟩, ⟨⟨H8, H9⟩, H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : g + h * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  generalize P.pow (g + h * x) q = X4 at *
  generalize eD1 : g + h * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "h" then 0 else if k = "q" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors, rubi01_01_01_04Rule043FourLinearPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "h" then 0 else if k = "q" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors, rubi01_01_01_04Rule043FourLinearPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_real

theorem rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "h" then 0 else if k = "q" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_01_04Rule043FourLinearPowersExpansionWithWrittenDivisors_holds_complex

theorem rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "h" then 0 else if k = "q" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule041FourLinearPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The expansion with only the necessary tests for its written terms. -/
def rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate with
  id := "integration.rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:15"
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)] }

/-- The expansion with only the necessary tests for its written terms. -/
def rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate with
  id := "integration.rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:15"
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)] }

private theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.conditions rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.body rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.result rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "g" = g, env "h" = h, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, H6, H7⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H7)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hz1 : f ^ (k1 + 1) = f ^ k1
      * f := zpow_eq_of_exponent_shift (n := k1) H6 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 2) (r := f ^ k1 * f) (k1 + 1) (H6)
      (by push_cast; ring) (hz1)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))) (H10)⟩, ⟨H8, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H10⟩, ⟨⟨hp1.1, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H9)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "d" ∨ k = "b" ∨ k = "h" ∨ k = "m" then 0 else if k = "n" then -2 else 1
    (∀ c ∈ rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "d" ∨ k = "b" ∨ k = "h" ∨ k = "m" then 0 else if k = "n" then -2 else 1
    (∀ c ∈ rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_real

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "d" ∨ k = "b" ∨ k = "h" ∨ k = "m" then 0 else if k = "n" then -2 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_holds_complex

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "d" ∨ k = "b" ∨ k = "h" ∨ k = "m" then 0 else if k = "n" then -2 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The expansion with only the necessary tests for its written terms. -/
def rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate with
  id := "integration.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

private theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.conditions rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.body rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.result rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H7 := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := p + -1 * 1) (r := P.pow (e + f * x) p * (e + f
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : a + b * x ≠ 0 := fun h => H10 (by linear_combination (c + d * x) * h)
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ≠ 0 := fun h => H10 (by linear_combination (a + b * x) * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, hn2⟩, ⟨hp1.1, H9⟩, hn4⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (e + f * x) p = X1 at *
  generalize P.pow (g + h * x) q = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : a + b * x = D3 at *
  generalize eD4 : c + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "d" ∨ k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "d" ∨ k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate, rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
