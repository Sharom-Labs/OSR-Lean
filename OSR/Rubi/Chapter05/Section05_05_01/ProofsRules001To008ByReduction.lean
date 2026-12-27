module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_05_01.ProofsRules001To020ByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: integration by parts of the inverse secant -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_05_01Rule001ArcsecReduction.heads : List HeadSemantics := []

theorem rubi05_05_01Rule001ArcsecReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule001ArcsecReduction.conditions rubi05_05_01Rule001ArcsecReduction.body rubi05_05_01Rule001ArcsecReduction.result rubi05_05_01Rule001ArcsecReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_01Rule001ArcsecReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have hA := (hasDerivAt_id' t).fun_mul hW
  have q : ¬t * I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 s0
  refine ⟨fun v => v * I.fn .arccos (env "c" * v)⁻¹, fun _ => -1 * (env "c")⁻¹, _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rubi05_05_01Rule001ArcsecReduction_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule001ArcsecReduction.heads rubi05_05_01Rule001ArcsecReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule001ArcsecReduction.heads], fun E _ => rubi05_05_01Rule001ArcsecReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule001ArcsecReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule001ArcsecReduction.heads rubi05_05_01Rule001ArcsecReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule001ArcsecReduction.heads], fun E _ => rubi05_05_01Rule001ArcsecReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_05_01Rule002ArccscReduction.heads : List HeadSemantics := []

theorem rubi05_05_01Rule002ArccscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule002ArccscReduction.conditions rubi05_05_01Rule002ArccscReduction.body rubi05_05_01Rule002ArccscReduction.result rubi05_05_01Rule002ArccscReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_01Rule002ArccscReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ hf
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have hA := (hasDerivAt_id' t).fun_mul hW
  have q : ¬t * I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 s0
  refine ⟨fun v => v * I.fn .arcsin (env "c" * v)⁻¹, fun _ => (env "c")⁻¹, _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rubi05_05_01Rule002ArccscReduction_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule002ArccscReduction.heads rubi05_05_01Rule002ArccscReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule002ArccscReduction.heads], fun E _ => rubi05_05_01Rule002ArccscReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule002ArccscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule002ArccscReduction.heads rubi05_05_01Rule002ArccscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule002ArccscReduction.heads], fun E _ => rubi05_05_01Rule002ArccscReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.heads : List HeadSemantics := []

theorem rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.conditions rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.body rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.result rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have m1 : env "m" + 1 ≠ 0 := fun h => hc (by linear_combination h)
  have hU : P.powDefined (env "d" * t) (env "m") := by tauto
  have v0 := L.pow.ne_zero _ _ hU
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul v0
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have d2 := L.pow.shift_defined _ _ (-1) hU
  have e2 := L.pow.pow_add_int (env "d" * t) (env "m") (-1) v0
  have dU : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q1 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m1
  have q2 : ¬env "c" * (env "m" + 1) = 0 := mul_ne_zero c0 m1
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at d2 e2
  rw [show env "m" + -1 = env "m" + -1 * 1 by ring] at d2 e2
  refine ⟨fun v => P.pow (env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccos (env "c" * v)⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun _ => -1 * env "b" * env "d" * (env "c" * (env "m" + 1))⁻¹,
    _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1, e2]
    generalize P.pow (env "d" * t) (env "m") = X
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.heads rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.heads], fun E _ => rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.heads rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction.heads], fun E _ => rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.heads : List HeadSemantics := []

theorem rubi05_05_01Rule008XPowerTimesLinearInArccscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.conditions rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.body rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.result rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_01Rule008XPowerTimesLinearInArccscReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ hf
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have m1 : env "m" + 1 ≠ 0 := fun h => hc (by linear_combination h)
  have hU : P.powDefined (env "d" * t) (env "m") := by tauto
  have v0 := L.pow.ne_zero _ _ hU
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul v0
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have d2 := L.pow.shift_defined _ _ (-1) hU
  have e2 := L.pow.pow_add_int (env "d" * t) (env "m") (-1) v0
  have dU : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q1 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m1
  have q2 : ¬env "c" * (env "m" + 1) = 0 := mul_ne_zero c0 m1
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at d2 e2
  rw [show env "m" + -1 = env "m" + -1 * 1 by ring] at d2 e2
  refine ⟨fun v => P.pow (env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsin (env "c" * v)⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun _ => env "b" * env "d" * (env "c" * (env "m" + 1))⁻¹,
    _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1, e2]
    generalize P.pow (env "d" * t) (env "m") = X
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rubi05_05_01Rule008XPowerTimesLinearInArccscReduction_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.heads rubi05_05_01Rule008XPowerTimesLinearInArccscReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.heads], fun E _ => rubi05_05_01Rule008XPowerTimesLinearInArccscReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule008XPowerTimesLinearInArccscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.heads rubi05_05_01Rule008XPowerTimesLinearInArccscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule008XPowerTimesLinearInArccscReduction.heads], fun E _ => rubi05_05_01Rule008XPowerTimesLinearInArccscReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
