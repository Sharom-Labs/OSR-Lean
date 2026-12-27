module
public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules026To050AndVersion4_16Rules001To002
public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules023To027WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules028To042
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Three affine square roots with only the written divisors

The shifted exponent and the three pairwise determinants with the
numerator base are the factors of the written divisor. No half-integrality
or order test on the numerator exponent is used.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate with
    id := "integration.rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:33"
    conditions := [.ne (.app2 .add (.var "m") (.int 1))
      (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2
      .mul (.var "a") (.var "d")))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
    .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate with
    id := "integration.rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:32"
    conditions := [.ne (.app2 .add (.var "m") (.int
      1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1))
      (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var
      "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
    .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate with
    id := "integration.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:27"
    conditions := [.ne (.var "d") (.int 0),
    .ne
      (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions
      rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body
        rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.result
      rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : b * c + -(a * d) = w2 at *
  generalize hw3 : b * e + -(a * f) = w3 at *
  generalize hw4 : b * g + -(a * h) = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real : rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex : rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions
      rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body
        rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.result
      rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : b * c + -(a * d) = w2 at *
  generalize hw3 : b * e + -(a * f) = w3 at *
  generalize hw4 : b * g + -(a * h) = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real : rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex : rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body
        rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.result
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-3)) = P.pow (a + b * t) m / (a + b * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-2)) = W1 at *
  generalize P.pow (a + b * t) (m + (-3)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsOffAllCuts
  .complex :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "x" ∨ key = "m" ∨ key = "d" ∨ key = "f" ∨ key = "h" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions := by
  norm_num [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "x" ∨ key = "m" ∨ key = "d" ∨ key = "f" ∨ key = "h" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions := by
  norm_num [rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule032LinearPowerOverThreeSqrtsOfLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "x" ∨ key = "m" ∨ key = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions := by
  norm_num [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
