module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.conditions rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.body rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.result rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.integrals rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.heads rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.heads], fun E _ => rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.heads rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution.heads], fun E _ => rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.conditions rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.body rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.result rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.integrals rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  simp only [e1, x3, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.conditions rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.body rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.result rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hd0, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hz : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd0
  have d2 := ic.root_ne_zero d1 d0
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd0) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  simp only [eR, e1, x3, a1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
