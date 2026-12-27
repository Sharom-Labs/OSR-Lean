module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseHyperbolicSecant
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: substitution by the inverse function -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.conditions rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.body rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.result rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.integrals rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arccosh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := hc'.hasDerivAt_arccosh_reciprocal_near ic hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_tanh_arccosh_reciprocal L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (ArccoshValueLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (ArccoshValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.conditions rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.body rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.result rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.integrals rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_05_01Rule004PowerOfLinearInArccschSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arcsinh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 + ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_coth_arcsinh_reciprocal L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule004PowerOfLinearInArccschSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule004PowerOfLinearInArccschSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule004PowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.conditions rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.body rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.result rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.integrals rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arccosh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := hc'.hasDerivAt_arccosh_reciprocal_near ic hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_tanh_arccosh_reciprocal L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs c0 hm (by tauto : P.powDefined t (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  obtain ⟨p6, p7⟩ := L.pow_succ_exponent p2
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 c0
  simp only [a3, a4, p7, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (ArccoshValueLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (ArccoshValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.conditions rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.body rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.result rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.integrals rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arcsinh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 + ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_coth_arcsinh_reciprocal L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs c0 hm (by tauto : P.powDefined t (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  obtain ⟨p6, p7⟩ := L.pow_succ_exponent p2
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 c0
  simp only [a3, a4, p7, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

end

end OSR.Rubi
