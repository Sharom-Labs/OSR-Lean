module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.ProofsRule006LinearTimesCscPowerReduction
public import OSR.Rubi.Chapter04.Section04_05_10.ProofsRule007LinearPowerTimesCscPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Lowering the cosecant order with an affine weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written cosecant recurrence with only its three divisors protected. -/
def rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerate with
  id := "integration.rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:6"
  conditions := [.ne (.var "n") (.int 2),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.conditions
      rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.body
      rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.result rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions, rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).mul hco).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb2n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add ((((K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb2n.self_of_nhds ((hcs').const_mul _)).const_mul
    _).mul_const _).neg)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hg2 hb20
  grind
theorem rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions_holds_real : rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions_holds_complex : rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule006LinearTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- The written cosecant recurrence with only its three divisors protected. -/
def rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate with
  id := "integration.rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7"
  conditions := [.ne (.var "n") (.int 2),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.conditions
      rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.body
      rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.result rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions, rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul hco).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1m.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg)).add (h1.const_mul _)).add
    (h2.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * cn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30
  grind
theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions_holds_real : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions_holds_complex : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end OSR.Rubi
