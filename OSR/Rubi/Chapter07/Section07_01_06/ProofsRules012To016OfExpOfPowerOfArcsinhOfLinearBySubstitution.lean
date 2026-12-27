module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules001To016
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.conditions rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.body rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.result rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.integrals rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" * P.pow v (env "p")), fun v => (I.root (1 + (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)),
    fun v => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : env "a" * (env "p" * P.pow t (env "p" + -1) * 1) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t :=
    (L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.coth_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.coth_eq (I.fn .arcsinh (env "a" * P.pow t (env "p")))
  simp only [k2, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     clear du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.heads rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.heads], fun E _ => rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.heads rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution.heads], fun E _ => rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.conditions rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.body rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.result rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.integrals rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" + env "b" * v), fun v => (I.root (1 + (env "a" + env "b" * v) ^ 2) 2)⁻¹ * (env "b"),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  simp only [a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.heads rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.heads], fun E _ => rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.heads rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution.heads], fun E _ => rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.conditions rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.body rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.result rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.integrals rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" + env "b" * v), fun v => (I.root (1 + (env "a" + env "b" * v) ^ 2) 2)⁻¹ * (env "b"),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.heads rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.heads], fun E _ => rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.heads rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution.heads], fun E _ => rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
