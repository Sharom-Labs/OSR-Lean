module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRules007To008OfCscAndPowerOfLinearInCscByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cosecant reductions across the written divisors, without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #3: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #4: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #7: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.body
        rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.result
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hbb0 (by simp [ha, hb])
  have hg3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he1
    exact hbb0 (by simp [ha, hb])
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #8: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
        rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hbb0 (by simp [ha, hb])
  have hg3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he1
    exact hbb0 (by simp [ha, hb])
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #9: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #10: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
