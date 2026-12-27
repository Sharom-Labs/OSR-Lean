module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRule051CscSquaredTimesPowerOfLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRule054CscCubedTimesPowerOfLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules007To008OfCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules039To048WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules049To050OfPowerOfLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Lowering or raising a power beside cosecant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7"
  conditions := [.eq (.app2 .mul (.app2 .add (.var "m") (.int (-1)))
    (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)] }

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  rcases he1 with hm | hab
  · have hm' : m = 1 := by linear_combination hm
    subst m
    field_simp
    subst hz2
    ring
  · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hab)
    · field_simp
      subst hz2
      clear hn1 hn2 hb20
      grind
    · field_simp
      subst hz2
      clear hn1 hn2 hb20
      grind

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

def rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:49"
  conditions := [.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.conditions
      rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.body
      rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.result rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions, rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw2 hz2
  clear hn2 hn3 hb20
  grind

theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions_holds_real : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions_holds_complex : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- Raising the power requires only the printed denominators. -/
def rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the divisors printed in the cosecant recurrence. -/
def rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hg1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Keep the divisors printed in the cosecant recurrence. -/
def rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.conditions
      rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.body
      rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.result rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions, rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn4, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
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
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions_holds_real : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- Keep the divisors printed in the cosecant recurrence. -/
def rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn5, hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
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

theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
