module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules034To035
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: substitution by the inverse sine and cosine -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.conditions rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.body rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.result rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.integrals rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "a" * P.pow v (env "p")), fun v => (I.root (1 - (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)), fun _ => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t := (L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "a" * P.pow v (env "p")))) hu du0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.cot_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.cot_eq (I.fn .arcsin (env "a" * P.pow t (env "p")))
  rw [a1, a2] at k2
  simp only [k2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.heads rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.heads], fun E _ => rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.heads rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution.heads], fun E _ => rubi05_01_06Rule028PowerOfArcsinOfXPowerOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.conditions rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.body rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.result rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.integrals rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "a" * P.pow v (env "p")), fun v => -(I.root (1 - (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)), fun _ => -1 * (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t := (L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "a" * P.pow v (env "p")))) hu du0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.tan_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.tan_eq (I.fn .arccos (env "a" * P.pow t (env "p")))
  rw [a1, a2] at k2
  simp only [k2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.heads rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.heads], fun E _ => rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.heads rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution.heads], fun E _ => rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.conditions rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.body rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.result rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.integrals rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsin (env "a" + env "b" * v), fun v => (I.root (1 - (env "a" + env "b" * v) ^ 2) 2)⁻¹ * env "b", fun _ => 1 * (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "a" + env "b" * v))) hu b0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  have pb : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined (env "b") (-1) b0
  have pe : P.pow (env "b") (-1) = (env "b")⁻¹ := by simpa using L.pow.pow_int (env "b") (-1)
  have e2 : (env "b")⁻¹ * (-env "a" + (env "a" + env "b" * t)) = t := by
    field_simp
    ring
  simp only [a1, a2, pe, e2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.heads rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.heads], fun E _ => rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.heads rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution.heads], fun E _ => rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.conditions rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.body rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.result rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.integrals rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccos (env "a" + env "b" * v), fun v => -(I.root (1 - (env "a" + env "b" * v) ^ 2) 2)⁻¹ * env "b", fun _ => -1 * (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "a" + env "b" * v))) hu b0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  have pb : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined (env "b") (-1) b0
  have pe : P.pow (env "b") (-1) = (env "b")⁻¹ := by simpa using L.pow.pow_int (env "b") (-1)
  have e2 : (env "b")⁻¹ * (-env "a" + (env "a" + env "b" * t)) = t := by
    field_simp
    ring
  simp only [a1, a2, pe, e2, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.heads rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.heads], fun E _ => rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.heads rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution.heads], fun E _ => rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
