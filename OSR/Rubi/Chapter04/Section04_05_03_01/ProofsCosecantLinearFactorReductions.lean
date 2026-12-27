module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule001TwoFactorsOfLinearInCscTimesCscPowerReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule007CscTimesPowerOfLinearInCscTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule008CscTimesPowerOfLinearInCscTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules012To013OfPowerOfLinearInCscAndLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Linear-weight cosecant reductions without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #1: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.result rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors, rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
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
  generalize hw1 : A * b + -(a * B) = w1 at *
  field_simp
  subst hw1 hz2
  clear hn2 hn3 hg1 hb20
  grind

theorem rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #7: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn3 hn4 hb20
  grind

theorem rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #8: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5⟩ := hcs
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
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #13: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
        rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result
      rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn2, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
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
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #14: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.body
      rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.result rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors, rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
