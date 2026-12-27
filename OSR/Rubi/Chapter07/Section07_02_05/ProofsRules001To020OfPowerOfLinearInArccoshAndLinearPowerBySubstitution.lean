module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ProductsOfRoots
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.conditions rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.body rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.result rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.integrals rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize env "d" + env "e" * t = w at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.heads rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.heads], fun E _ => rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.heads rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution.heads], fun E _ => rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.conditions rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.body rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.result rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.integrals rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  simp only [e1, x3, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.heads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.heads], fun E _ => rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.heads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.heads], fun E _ => rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.conditions rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.body rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.result rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.integrals rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, p1, p2, hm⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1) * I.root (-1 * env "d1" * env "d2") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hz : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  obtain ⟨p3, p4⟩ := S.neg_mul_pos _ _ p1 p2
  obtain ⟨q1, q2, q3⟩ := split_root_const L p1 p3 p4 hr hr2 (by rw [h₁]; ring) (by rw [h₂]; ring) g2 g1 A0 B0
  simp only [q3, e1, x3, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (-1 * env "d1" * env "d2") 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.heads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.heads], fun E _ => rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.heads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.heads], fun E _ => rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
