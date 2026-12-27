module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRules034To040OfPowerOfLinearInCscAndCscPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cosecant reductions across the written divisors, without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #23: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.body
      rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.result rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors, rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #24: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.body
      rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.result rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors, rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #27: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hn4 hn5 hb20 hb40
  grind

theorem rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #28: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hn4 hn5 hb20 hb40
  grind

theorem rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #31: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hn4 hb20 hb40
  grind

theorem rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #32: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hn4 hb20 hb40
  grind

theorem rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #33: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn2 hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #34: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn2 hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
