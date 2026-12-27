module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRule004
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.2: integration by parts and the substitution by `a + b arcsinh(c x)` in one step -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.conditions rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.body rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.result rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.integrals rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.substs := by
  refine L.substitution_holds_of_open_map_with_boundary_term hM fun env hc => ?_
  simp only [rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hm, n0, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (env "c" * v),
    fun v => env "b" * ((I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c")),
    fun v => -(env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * I.root (1 + env "c" ^ 2 * v ^ 2) 2 *
      P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") +
      P.pow v (env "m") * v⁻¹ * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") *
        (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) *
        (env "b" * env "c" * (env "n" + 1) * I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ *
        (env "m" + (env "m" + 1) * (env "c" * v) ^ 2),
    fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined t (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hx
  have w0 := L.pow.ne_zero _ _ hw
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := ((ic.arcsinh _ hf).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arcsinh (env "c" * t) := by
    field_simp
    ring
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  obtain ⟨y1, y2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L x1 (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have eQ : 1 + env "c" ^ 2 * t ^ 2 = 1 + (env "c" * t) ^ 2 := by ring
  have hr' := eQ ▸ hr
  have dQ : HasDerivAt (fun v => I.root (1 + env "c" ^ 2 * v ^ 2) 2)
      (env "c" ^ 2 * t * (I.root (1 + (env "c" * t) ^ 2) 2)⁻¹) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).const_add 1
    refine ((ic.root _ hr' (eQ ▸ z0)).comp t h1).congr_deriv ?_
    rw [eQ]
    push_cast
    field_simp
  have dX := L.pow.deriv _ _ hx
  have dW := (L.pow.deriv _ _ w1).comp t hd
  rw [add_sub_cancel_right] at dW
  have ex := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have hB := ((dX.fun_mul dQ).fun_mul dW).mul_const (env "b" * env "c" * (env "n" + 1))⁻¹
  simp only [e0, a1, x3, y2, w2, ex, eQ, Function.comp_apply, zpow_neg, zpow_one] at hB ⊢
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), hasDerivAt_const _ _, hB.congr_deriv ?_, ?_⟩
  · clear hB dW dX dQ hd hu
    generalize P.pow t (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    field_simp
    rw [rs]
    ring
  clear hB dW dX dQ hd hu
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)
  | (generalize P.pow t (env "m") = X at *
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     field_simp
     ring)

theorem rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
    (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
