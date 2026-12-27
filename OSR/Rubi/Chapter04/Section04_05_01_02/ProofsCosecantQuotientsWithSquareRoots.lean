module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules035To036OfSqrtOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules037To038OfCscPowerByReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules074To075OfSqrtOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules077To085OfCscPower
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc -- shake: keep (states a rule named directly below)
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc -- shake: keep (states a rule named directly below)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosecant recurrences without exponent selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion with
  id := "integration.rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.body rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.result
      rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions, rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hg1 : b ≠ 0 := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_d : d ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-3))) (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hf, hn⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -3 = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0
    ∨
      P.powDefined (f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + -3 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hf, hn⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬n = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
      P.powDefined (f * n * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * n * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((hco.mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + 1 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-3))) (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, hb, hn⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((((Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, Toolkit.pow_add_neg_three K _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsq := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  obtain rfl : a = R ^ 2 - b * s⁻¹ := by
    rw [hR]
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + -3 = w at *
  field_simp
  subst hw
  have h3 : P.pow d 3 = d ^ 3 := by simpa using K.pow_int d 3
  rw [h3]
  linear_combination V * d ^ 3 * (2 * s * (n + -2) * R ^ 2 + b) * hsq

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.body
      rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, ha, hn⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn .csc (e + f * v))
    hb1p.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsc := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  have hR2 : b = (R ^ 2 - a) * s := by
    rw [hR]
    field_simp
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + 3 = w at *
  field_simp
  subst hw
  grind

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

end

end OSR.Rubi
