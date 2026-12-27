module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: integration by parts with `√(d + e x²) = √d √(1 + c² x²)` for `d > 0`, and `(d + e x²)^p` as a product with a square root -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne_zero d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have dY : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (env "e" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
  have hB := ((dX.fun_mul dY).fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * (env "d" + env "e" * v ^ 2) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv dY
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    simp only [he]
    field_simp
    simp only [rs, ds]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne_zero d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have dY : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (env "e" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
  have hB := ((dX.fun_mul dY).fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * (env "d" + env "e" * v ^ 2) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv dY
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    simp only [he]
    field_simp
    simp only [rs, ds]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.conditions rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.body rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.result rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne_zero d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have hB := (dX.fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "g" * env "m") * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.conditions rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.body rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.result rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne_zero d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have hB := (dX.fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "g" * env "m") * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads : List HeadSemantics := []

theorem rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have hr := H _ _ hy hc
  have r0 := L.root_ne_zero hr Y0
  have h1 := L.root_pow _ (env "p" + -1 * 1 * 2⁻¹) hr Y0
  have h2 : P.pow (env "d" + env "e" * t ^ 2) (env "p") = P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) * I.root (env "d" + env "e" * t ^ 2) 2 := by
    have h3 := (L.alg.add _ _ (2⁻¹ : 𝕜) h1 (L.root_pow _ _ hr Y0)).2
    rw [L.pow_half _ Y0] at h3
    rw [← h3]; congr 1; ring
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [h2]
     ring)

theorem rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ => rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ => rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

noncomputable def rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads : List HeadSemantics := []

theorem rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have hr := H _ _ hy hc
  have r0 := L.root_ne_zero hr Y0
  have h1 := L.root_pow _ (env "p" + 1 * 2⁻¹) hr Y0
  have h2 : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (I.root (env "d" + env "e" * t ^ 2) 2)⁻¹ * P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1 * 2⁻¹) := by
    have h3 := (L.alg.add _ _ (2⁻¹ : 𝕜) hy (L.root_pow _ _ hr Y0)).2
    rw [L.pow_half _ Y0] at h3
    rw [one_mul, h3]; field_simp
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [h2]
     ring)

theorem rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ => rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads], fun E _ => rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

end OSR.Rubi
