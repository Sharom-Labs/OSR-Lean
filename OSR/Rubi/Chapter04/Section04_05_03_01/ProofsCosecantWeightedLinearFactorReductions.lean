module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
public import OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules039To040WithPowersOfLinearInCscAndCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Linear-weight cosecant reductions without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #29: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hn3 := left_ne_zero_of_mul hb20
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v))
    hb2p.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn3 hn4 hn5 hb20 hb2c tri hs0
  grind

theorem rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

/-- #30: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #33: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 := pow_ne_zero 2 hn3
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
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
  clear hn3 hn4 hn5 hn6 hg1 hb20
  grind

theorem rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #34: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate with
  id := "integration.rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.body
      rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.result rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors, rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn3 hn4 hn5 hn6 hb20 hb40
  grind

theorem rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #39: the cosecant recurrence on the domain of the written formula. -/
def rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.conditions
      rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.body
      rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.result rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors, rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn3, hn4, hn5⟩ := hcs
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
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn3 hn4 hn5 hg1 hb20 hb40
  grind

theorem rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
