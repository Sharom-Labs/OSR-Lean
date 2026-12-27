module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules001To021
public import OSR.Toolkit.ProductsOfRoots
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.conditions rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.body rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.result rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.integrals rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  have p0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" * P.pow v (env "p")), fun v => ((I.root (-1 + (env "a" * P.pow v (env "p"))) 2)⁻¹ * (I.root (1 + (env "a" * P.pow v (env "p"))) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1))),
    fun v => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p")) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" * P.pow v (env "p")) := hN.mono fun v hv => by tauto
  have a0 : env "a" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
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
  have B0 := cc.ne _ _ _ hNN hu du0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.tanh_of (I.fn .arccosh (env "a" * P.pow t (env "p"))) (by rw [a2]; exact u0)
  have k2 := L.fn.tanh_eq (I.fn .arccosh (env "a" * P.pow t (env "p")))
  simp only [k2, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     clear du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root (1 + (env "a" * P.pow t (env "p"))) 2 = A at *
     generalize I.root (-1 + (env "a" * P.pow t (env "p"))) 2 = B at *
     field_simp)

theorem rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.heads rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.heads], fun E _ => rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.heads rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution.heads], fun E _ => rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.conditions rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.body rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.result rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.integrals rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" + env "b" * v), fun v => ((I.root (-1 + (env "a" + env "b" * v)) 2)⁻¹ * (I.root (1 + (env "a" + env "b" * v)) 2)⁻¹ * (env "b")),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" + env "b" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" + env "b" * v) := hN.mono fun v hv => by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have B0 := cc.ne _ _ _ hNN hu b0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  simp only [a1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize I.root (1 + (env "a" + env "b" * t)) 2 = A at *
     generalize I.root (-1 + (env "a" + env "b" * t)) 2 = B at *
     field_simp)

theorem rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.heads rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.heads], fun E _ => rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.heads rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution.heads], fun E _ => rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.conditions rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.body rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.result rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.integrals rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" + env "b" * v), fun v => ((I.root (-1 + (env "a" + env "b" * v)) 2)⁻¹ * (I.root (1 + (env "a" + env "b" * v)) 2)⁻¹ * (env "b")),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" + env "b" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" + env "b" * v) := hN.mono fun v hv => by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have B0 := cc.ne _ _ _ hNN hu b0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize I.root (1 + (env "a" + env "b" * t)) 2 = A at *
     generalize I.root (-1 + (env "a" + env "b" * t)) 2 = B at *
     field_simp)

theorem rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.heads rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.heads], fun E _ => rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.heads rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution.heads], fun E _ => rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)
    ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (h1 : I.fn .arccosh (I.root 1 2) = 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.conditions rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.body rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.result rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.integrals rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2,
    fun v => 2⁻¹ * (I.root (1 + env "b" * v ^ 2) 2)⁻¹ * (env "b" * (2 * v)),
    fun v => I.root (-1 + I.root (1 + env "b" * v ^ 2) 2) 2 * I.root (1 + I.root (1 + env "b" * v ^ 2) 2) 2 *
      (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (I.root (1 + env "b" * v ^ 2) 2) := hN.mono fun v hv => by tauto
  have hw : P.powDefined (I.fn .arccosh (I.root (1 + env "b" * t ^ 2) 2)) (env "n") := by tauto
  have hr : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have r0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have t0 : t ≠ 0 := fun h => L.pow.ne_zero _ _ hw (by
    rw [h, show 1 + env "b" * (0 : 𝕜) ^ 2 = 1 by ring]
    exact h1)
  have rs := ic.root_sq _ hr
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := hasDerivAt_root_comp ic hu hr (ic.radicand_ne_zero_of_root_ne_zero hr r0)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have B0 := cc.ne _ _ _ hNN hd (by
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero r0)) (mul_ne_zero b0 (mul_ne_zero h2 t0)))
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have dA := hasDerivAt_root_comp ic (hd.const_add 1) g2 A0
  have dB := hasDerivAt_root_comp ic (hd.const_add (-1)) g1 B0
  have dx : HasDerivAt (fun v => (env "b" * v)⁻¹) (-(env "b") * ((env "b" * t) ^ 2)⁻¹) t := by
    exact ((hasDerivAt_inv (mul_ne_zero b0 t0)).comp t ((hasDerivAt_id' t).const_mul (env "b"))).congr_deriv (by ring)
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero r0)) (mul_ne_zero b0 (mul_ne_zero h2 t0)),
    ((dB.fun_mul dA).fun_mul dx).congr_deriv ?_, ?_⟩
  · beta_reduce
    clear hN hNN ht dA dB dx hd hu
    generalize I.root (1 + env "b" * t ^ 2) 2 = s at *
    generalize I.root (1 + s) 2 = A at *
    generalize I.root (-1 + s) 2 = B at *
    have k : A ^ 2 * B ^ 2 = env "b" * t ^ 2 := by
      rw [sA, sB]
      linear_combination rs
    field_simp
    linear_combination (env "b" * t ^ 2) * (sA + sB) - 2 * s * k
  repeat' apply And.intro
  all_goals first
  | assumption
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hN hNN ht dA dB dx hd hu
     generalize P.pow (I.fn .arccosh (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     field_simp)

theorem rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real (by
      change Real.arcosh √1 = 0
      simp)⟩

theorem rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
    (ArccoshDerivativeLaws.complex_with_heads E) nonzeroDerivativeMapsAreOpen_complex (by
      change ComplexFunctions.arccosh ((1 : ℂ) ^ (2⁻¹ : ℂ)) = 0
      simp [ComplexFunctions.arccosh, ComplexFunctions.sqrt])⟩

end

end OSR.Rubi
