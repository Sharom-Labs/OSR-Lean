module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules004To005OfCscPowerAndQuadraticBinomialInCsc
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules011To012WithPowersOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules013To014OfPowerOfLinearInCscByReduction
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules015To016OfPowerOfLinearInCscByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cosecant integration with polynomial weights, without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #5: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg2 := left_ne_zero_of_mul hb20
  have hg1 := pow_ne_zero 2 hg2
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  field_simp
  subst hw1 hz2
  clear hn2 hn3 hg1 hg2 hb20
  grind

theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #12: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hg2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hb20 (by simp [ha, hb])
  have hg3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he1
    exact hb20 (by simp [ha, hb])
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #13: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hg2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hb20 (by simp [ha, hb])
  have hg3 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he1
    exact hb20 (by simp [ha, hb])
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #16: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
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
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
