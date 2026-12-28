module
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules009To010OfLinearPowerAndQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules011To012OfLinearPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules026To041OfLinearPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Linear quadratic reductions with written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:20"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body
        rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
      rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "a" then -1 else if key = "x" then 2 else if key = "n" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:21"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne
      (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body
        rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
      rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "a" then -1 else if key = "x" then 2 else if key = "n" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule011LinearPowerTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:45"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.app2 .add (.var "n") (.int
      1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body
        rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
      rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (n + 2) = P.pow (c + d * t) n * (c + d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (c + d * t) (n + 2) = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : b * c ^ 2 + a * d ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 0 else if key = "p" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
