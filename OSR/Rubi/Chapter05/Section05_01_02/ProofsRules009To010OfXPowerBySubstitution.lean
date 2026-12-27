module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules009To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionByParts

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: `xᵐ (a + b arcsin(c x))ⁿ`, by parts and with `y = a + b arcsin(c x)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The term outside the integral, with `s = 1` for the inverse sine and `s = -1` for the inverse cosine. -/
theorem Section05_01_02.hasDerivAt_inverse_sine_parts_boundary_term [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) {W : 𝕜 → 𝕜} {a b c m n s t : 𝕜}
    (b0 : b ≠ 0) (c0 : c ≠ 0) (n1 : n + 1 ≠ 0) (hs : s * s = 1)
    (hW : HasDerivAt W (s * c * (I.root (1 - (c * t) ^ 2) 2)⁻¹) t) (z0 : 1 - (c * t) ^ 2 ≠ 0)
    (hr : I.rootDefined (1 - (c * t) ^ 2) 2) (hm : P.powDefined t m) (hn : P.powDefined (a + b * W t) n) :
    HasDerivAt (fun v => s * (P.pow v m * I.root (1 + -1 * c ^ 2 * v ^ 2) 2 * P.pow (a + b * W v) (n + 1) *
      (b * c * (n + 1))⁻¹))
      (P.pow t m * P.pow (a + b * W t) n + s * (P.pow t (m + -1) * P.pow (a + b * W t) (n + 1) *
        (m - (m + 1) * (c * t) ^ 2) * (I.root (1 - (c * t) ^ 2) 2)⁻¹ * (b * c * (n + 1))⁻¹)) t := by
  have K := L.pow
  have e1 : 1 - (c * t) ^ 2 = 1 + -1 * c ^ 2 * t ^ 2 := by ring
  have r2 := ic.root_sq _ hr
  have r0 := ic.root_ne_zero hr z0
  have t0 := K.ne_zero _ _ hm
  have y0 := K.ne_zero _ _ hn
  rw [e1] at z0 hr r0 r2 hW ⊢
  have hn' : P.powDefined (a + b * W t) (n + 1) := K.defined_of_eq_add_int 1 hn (by push_cast; ring)
  have d1 := L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hm)
  have d2 := (ic.root _ hr z0).comp t (((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).const_add 1)
  have d3 := L.hasDerivAt_pow_comp ((hW.const_mul b).const_add a) (.inr hn')
  have p1 : P.pow t m = P.pow t (m + -1) * t := by
    have := K.pow_eq_pow_mul_zpow (p := m + -1) (q := m) 1 t0 (by push_cast; ring)
    simpa using this
  have p2 : P.pow (a + b * W t) (n + 1) = P.pow (a + b * W t) n * (a + b * W t) := by
    have := K.pow_eq_pow_mul_zpow (p := n) (q := n + 1) 1 y0 (by push_cast; ring)
    simpa using this
  refine ((((d1.fun_mul d2).fun_mul d3).mul_const (b * c * (n + 1))⁻¹).const_mul s).congr_deriv ?_
  simp only [Function.comp, add_neg_cancel_right, Nat.cast_ofNat, Nat.add_one_sub_one, _root_.pow_one, p1, p2]
  clear hW d1 d2 d3
  generalize I.root (1 + -1 * c ^ 2 * t ^ 2) 2 = r at *
  generalize P.pow t (m + -1) = X
  generalize P.pow (a + b * W t) n = Y
  generalize a + b * W t = y at *
  field_simp
  linear_combination s * X * Y * m * y * r2 + X * Y * r * t * c * b * (n + 1) * hs

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.conditions rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.body rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.result rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.integrals rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.substs := by
  refine L.substitution_holds_near_point_with_boundary_term fun env hc t hF => ?_
  simp only [rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨k, hk⟩, n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have K := L.pow
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => hv.2.1) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ hA
  have r0 := ic.root_ne_zero hr z0
  have t0 := K.ne_zero _ _ hm
  have hW : HasDerivAt (fun v => I.fn .arcsin (env "c" * v))
      (1 * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arcsin _ hA z0).comp t hu).congr_deriv (by ring)
  have eS : I.sin (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arcsin (env "c" * t) by field_simp; ring]
    exact V.sin_arcsin _ hA
  have hc1 : P.powDefined (env "c") (env "m" + 1) := by
    have := K.int_defined (env "c") (k + 1) c0
    rwa [show ((k + 1 : ℤ) : 𝕜) = env "m" + 1 by rw [hk]; push_cast; ring] at this
  have ec : P.pow (env "c") (env "m" + 1) = env "c" ^ (k + 1) := by
    rw [← K.pow_int, hk]
    push_cast
    rfl
  have eM : ∀ u, P.pow u (env "m" + -1 * 1) = u ^ (k - 1) := fun u => by
    rw [← K.pow_int, hk]
    congr 1
    push_cast
    ring
  have c1 := zpow_ne_zero (k + 1) c0
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    K.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), Section05_01_02.hasDerivAt_inverse_sine_parts_boundary_term L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.sin (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arcsin (env "c" * t)) :=
      (L.fn.sin _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have h1 := hS.continuousAt.eventually_ne (y := 0) (by beta_reduce; rw [eS]; exact mul_ne_zero c0 t0)
    filter_upwards [h1, K.defined_nhds _ _ (n2 _ hn)] with w h2 h3
    refine ⟨h3, ⟨⟨b0, b0⟩, ?_⟩, b0, b0⟩
    have := K.int_defined _ (k - 1) h2
    rwa [show ((k - 1 : ℤ) : 𝕜) = env "m" + -1 * 1 by rw [hk]; push_cast; ring] at this
  · beta_reduce
    rw [eS, eM, ec, show P.pow t (env "m" + -1) = t ^ (k - 1) by rw [← eM, mul_one], mul_zpow,
      show env "c" ^ (k + 1) = env "c" ^ (k - 1) * env "c" ^ 2 by
        rw [← zpow_natCast, ← zpow_add₀ c0]; congr 1; push_cast; ring]
    have c2 := zpow_ne_zero (k - 1) c0
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    generalize env "c" ^ (k - 1) = C at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ h2
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, hc1,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (by rwa [ec])) n1'⟩

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ => rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ =>
    rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.conditions rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.body rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.result rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.integrals rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.substs := by
  refine L.substitution_holds_near_point_with_boundary_term fun env hc t hF => ?_
  simp only [rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨k, hk⟩, n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have K := L.pow
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => ((ic.arccos_iff _).1 hv.2.1)) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hA)
  have r0 := ic.root_ne_zero hr z0
  have t0 := K.ne_zero _ _ hm
  have hW : HasDerivAt (fun v => I.fn .arccos (env "c" * v))
      ((-1) * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arccos _ ((ic.arccos_iff _).1 hA) z0).comp t hu).congr_deriv (by ring)
  have eS : I.cos (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccos (env "c" * t) by field_simp; ring]
    exact V.cos_arccos _ hA
  have hc1 : P.powDefined (env "c") (env "m" + 1) := by
    have := K.int_defined (env "c") (k + 1) c0
    rwa [show ((k + 1 : ℤ) : 𝕜) = env "m" + 1 by rw [hk]; push_cast; ring] at this
  have ec : P.pow (env "c") (env "m" + 1) = env "c" ^ (k + 1) := by
    rw [← K.pow_int, hk]
    push_cast
    rfl
  have eM : ∀ u, P.pow u (env "m" + -1 * 1) = u ^ (k - 1) := fun u => by
    rw [← K.pow_int, hk]
    congr 1
    push_cast
    ring
  have c1 := zpow_ne_zero (k + 1) c0
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    K.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), Section05_01_02.hasDerivAt_inverse_sine_parts_boundary_term L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.cos (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arccos (env "c" * t)) :=
      (L.fn.cos _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have h1 := hS.continuousAt.eventually_ne (y := 0) (by beta_reduce; rw [eS]; exact mul_ne_zero c0 t0)
    filter_upwards [h1, K.defined_nhds _ _ (n2 _ hn)] with w h2 h3
    refine ⟨h3, ⟨⟨b0, b0⟩, ?_⟩, b0, b0⟩
    have := K.int_defined _ (k - 1) h2
    rwa [show ((k - 1 : ℤ) : 𝕜) = env "m" + -1 * 1 by rw [hk]; push_cast; ring] at this
  · beta_reduce
    rw [eS, eM, ec, show P.pow t (env "m" + -1) = t ^ (k - 1) by rw [← eM, mul_one], mul_zpow,
      show env "c" ^ (k + 1) = env "c" ^ (k - 1) * env "c" ^ 2 by
        rw [← zpow_natCast, ← zpow_add₀ c0]; congr 1; push_cast; ring]
    have c2 := zpow_ne_zero (k - 1) c0
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    generalize env "c" ^ (k - 1) = C at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ ((ic.arccos_iff _).1 h2)
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, hc1,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (by rwa [ec])) n1'⟩

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ => rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ =>
    rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

end OSR.Rubi
