module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules001To003OfCscPower
public import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules008To011WithPowersOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules012To016OfPowersOfLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Elementary cosecant recurrences at all orders with a defined result. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #2: use the divisors of the written recurrence, not its selection tests. -/
def rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_05_01_01Rule002CscPowerReductionNondegenerate with
  id := "integration.rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.conditions
      rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.body
        rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.result
      rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors, rubi04_05_01_01Rule002CscPowerReductionNondegenerate, rubi04_05_01_01Rule002CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors_holds_real : rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule002CscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #3: use the divisors of the written recurrence, not its selection tests. -/
def rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_05_01_01Rule003CscPowerReductionNondegenerate with
  id := "integration.rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.conditions
      rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.body
        rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.result
      rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors, rubi04_05_01_01Rule003CscPowerReductionNondegenerate, rubi04_05_01_01Rule003CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 := left_ne_zero_of_mul hbb0
  have hg3 := pow_ne_zero 2 hg1
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  field_simp
  grind

theorem rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors_holds_real : rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule003CscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #10: use the divisors of the written recurrence, not its selection tests. -/
def rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .mul (.var "b")
        (.app2 .mul (.app2 .add (.var "n") (.int (-2)))
          (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate, rubi04_05_01_01Rule010PowerOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hg1 hb20
  rcases he1 with hb | hn | hs
  · subst b
    ring
  · have hn' : n = 2 := by linear_combination hn
    subst n
    grind
  · grind


theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #12: use the divisors of the written recurrence, not its selection tests. -/
def rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_01_01Rule012PowerOfLinearInCscReductionNondegenerate, rubi04_05_01_01Rule012PowerOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hg3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hb20 (by simp [ha, hb])
  have hg2 := pow_ne_zero 2 hg3
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (c + d * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule012PowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
