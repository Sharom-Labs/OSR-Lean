module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules017To018
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: substitution by the inverse function -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.conditions rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.body rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.result rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.integrals rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arccos ((env "c" + env "d" * v))⁻¹, fun v => 1 * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  have eq : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * ((env "c" + env "d" * t)) = env "d" * (env "e" + env "f" * t) := by ring
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  simp only [a3, a4, eq, p3, p5]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.heads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.heads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

noncomputable def rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.conditions rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.body rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.result rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.integrals rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arcsin ((env "c" + env "d" * v))⁻¹, fun v => (-1) * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
  have eq : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * ((env "c" + env "d" * t)) = env "d" * (env "e" + env "f" * t) := by ring
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  simp only [a3, a4, eq, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.heads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.heads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.conditions rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.body rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.result rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.integrals rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccos ((env "a" + env "b" * v))⁻¹, fun v => 1 * (env "b" * (I.root (1 - ((env "a" + env "b" * v))⁻¹ ^ 2) 2 * (env "a" + env "b" * v) ^ 2)⁻¹), fun _ => (1 * (env "b")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "a" + env "b" * t))⁻¹ := by tauto
  have u0 : (env "a" + env "b" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "a" + env "b" * v)) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu b0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  have eq : -1 * env "a" * P.pow (env "b") (-1) + (env "a" + env "b" * t) * P.pow (env "b") (-1) = t := by
    rw [L.pow.pow_neg_one]
    field_simp
    ring
  have b1 : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined _ (-1) b0
  have ht1 := ht.1
  rw [← eq] at ht1
  simp only [a3, a4, eq]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero b0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "a" + env "b" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.heads rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.heads rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.conditions rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.body rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.result rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.integrals rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsin ((env "a" + env "b" * v))⁻¹, fun v => (-1) * (env "b" * (I.root (1 - ((env "a" + env "b" * v))⁻¹ ^ 2) 2 * (env "a" + env "b" * v) ^ 2)⁻¹), fun _ => (-1 * (env "b")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "a" + env "b" * t))⁻¹ := by tauto
  have u0 : (env "a" + env "b" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "a" + env "b" * v)) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu b0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
  have eq : -1 * env "a" * P.pow (env "b") (-1) + (env "a" + env "b" * t) * P.pow (env "b") (-1) = t := by
    rw [L.pow.pow_neg_one]
    field_simp
    ring
  have b1 : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined _ (-1) b0
  have ht1 := ht.1
  rw [← eq] at ht1
  simp only [a3, a4, eq]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero b0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "a" + env "b" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.heads rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.heads rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution.heads], fun E _ => rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

end

end OSR.Rubi
