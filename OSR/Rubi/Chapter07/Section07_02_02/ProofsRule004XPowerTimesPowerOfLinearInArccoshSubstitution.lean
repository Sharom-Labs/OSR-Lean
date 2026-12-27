module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRule004
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.WeightedArccosh
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: a term outside the integral and a substitution by `a + b arccosh(c x)`

The power of `a + b arccosh(c x)` rises by 1. Over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.conditions rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.body rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.result rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.integrals rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.substs := by
  refine L.substitution_holds_of_open_map_with_boundary_term hM fun env hc => ?_
  simp only [rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hm, hn, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v),
    fun v => env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"),
    fun v => (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) *
      P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") -
      (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹ *
        (P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) *
          P.pow (env "c" * v) (env "m" + -1 * 1) * (env "m" + -1 * (env "m" + 1) * (env "c" * v) ^ 2) *
          (env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"))),
    fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have hx : P.powDefined t (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by
    simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have t0 := L.pow.ne_zero _ _ hx
  have w0 := L.pow.ne_zero _ _ hw
  have hd := (((cc.arccosh _ hf B0).comp t hu).const_mul (env "b")).const_add (env "a")
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  obtain ⟨x5, x6⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L x1 (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  have H := IsArccoshWeightAt.of_quadratic_radicand (d := 1) (e := -env "c" ^ 2) L cc c0 hNN (by ring)
    (by
      rw [show 1 + -env "c" ^ 2 * t ^ 2 = -((1 + env "c" * t) * (-1 + env "c" * t)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero A0 B0)) w0
  have hp := L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hx)
  have xe := L.pow.pow_add_int t (env "m") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at xe
  have D := (H.hasDerivAt_factor_mul_weight_pow (hp.fun_mul sS.2) hw 1 (by push_cast; ring : env "n" + 1 = _)).mul_const
    (env "b" * env "c" * (env "n" + 1))⁻¹
  simp only [e0, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), hasDerivAt_const _ _,
    D.congr_deriv ?_, ?_⟩
  · clear D hd hp hN hNN ht sS H
    beta_reduce
    simp only [xe, x6, x3, w2, zpow_neg, zpow_one]
    have X0 := L.alg.ne_zero _ _ hx
    generalize P.pow t (env "m") = X at *
    generalize P.pow (env "c") (env "m" + 1) = K at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at *
    generalize I.root (1 + env "c" * t) 2 = A at *
    generalize I.root (-1 + env "c" * t) 2 = B at *
    field_simp
    simp only [sA, sB]
    ring
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)
  | tauto
  | ring

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.heads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.heads], fun E _ => rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.heads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.heads], fun E _ => rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)
    (InverseFunctionDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
