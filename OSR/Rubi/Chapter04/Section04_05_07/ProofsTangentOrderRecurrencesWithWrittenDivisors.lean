module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule023TanPowerTimesSecPowerReduction with
    id := "integration.rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "n")) (.var "m")) (.int (-1))) (.int 0)] }

theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.body
      rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.result rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_05_07Rule023TanPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * I.tan (e + f * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * P.pow (c * I.fn UnaryOperation.sec (e + f * v)) n) hb5.self_of_nhds
    ((K.hasDerivAt_comp_div (f := fun v => c * I.fn UnaryOperation.sec (e + f * v)) hb4.self_of_nhds
    (hse.const_mul _)).const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hb20 hb40 hb50 hb2c hb4c hb5c tri hc0 hs0
  grind


theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule023TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients


def rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule024TanPowerTimesSecPowerReduction with
    id := "integration.rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.body
      rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.result rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors, rubi04_05_07Rule024TanPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := left_ne_zero_of_mul hb20
  have hg2 : ¬m + 1 = 0 := hn1
  have hg3 : ¬d ^ 2 = 0 := pow_ne_zero _ hg1
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * I.tan (e + f * v)) hb2p.self_of_nhds
    (ht.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * P.pow
    (c * I.fn UnaryOperation.sec (e + f * v)) n) hb5.self_of_nhds ((K.hasDerivAt_comp_div
    (f := fun v => c * I.fn UnaryOperation.sec (e + f * v)) hb4.self_of_nhds (hse.const_mul _)).const_mul
    _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn UnaryOperation.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hb50 hb2c hb4c hb5c tri hc0 hs0
  grind


theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule024TanPowerTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients


end OSR.Rubi
