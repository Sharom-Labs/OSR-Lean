module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: substitution by the inverse function -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arccos ((env "c" * v))⁻¹, fun v => 1 * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

noncomputable def rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule004PowerOfLinearInArccscSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.body rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.result rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi05_05_01Rule004PowerOfLinearInArccscSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arcsin ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule004PowerOfLinearInArccscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule004PowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule004PowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_01Rule004PowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule004PowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule004PowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule004PowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

noncomputable def rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arccos ((env "c" * v))⁻¹, fun v => 1 * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs c0 hm (by tauto : P.powDefined t (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  obtain ⟨p6, p7⟩ := L.pow_succ_exponent p2
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 c0
  simp only [a3, a4, p7, p3, p5]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

noncomputable def rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.body rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.result rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arcsin ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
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

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

end

end OSR.Rubi
