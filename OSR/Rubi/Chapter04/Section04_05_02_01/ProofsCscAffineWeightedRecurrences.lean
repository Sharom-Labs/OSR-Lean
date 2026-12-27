module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules013To015OfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules016To019OfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules020To021OfPowerOfLinearInCscAndLinearInCscByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cosecant recurrences for affine powers, on the domain of the written result. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #15: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn2, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn2 hg1 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn2 hg1 hb20
    grind

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #16: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn3 hg1 hb20
  grind

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #20: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn2, hg2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using he1
    exact hb20 (by simp [ha, hb])
  have hg1 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using he1
    exact hb20 (by simp [ha, hb])
  have hg3 := pow_ne_zero 2 hg4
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
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2
    clear hn2 hg1 hg2 hg3 hg4 hb20
    grind
  · field_simp
    subst hw1 hw2 hz2
    clear hn2 hg1 hg2 hg3 hg4 hb20
    grind

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #21: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3, hn4, hg1⟩ := hcs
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
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn2 hn3 hn4 hg1 hb20
  grind

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #22: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion with
  id := "integration.rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors"
  conditions := [] }

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.conditions
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.body rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.result
      rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.integrals := by
  intro env _ t hF
  simp [rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors, rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors_holds_real : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors_holds_complex : rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule022PowerOfLinearInCscTimesLinearInCscExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
