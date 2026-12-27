module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rule056
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReciprocalLocalFactor
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.ScaledConjugatePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: exponentials of inverse hyperbolic tangents for every exponent

`exp(n arctanh(w)) = (1 + w)^(n/2)/(1 - w)^(n/2)` wherever `arctanh(w)` has a value (`conjugatePowers_arctanh`), for every `n`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.body rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.result rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -P.pow t (env "m") * e1

theorem rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.body rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.result rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.conditions rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.body rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.result rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.integrals rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * P.pow v (env "m") * P.pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (neg_ne_zero.2 one_ne_zero : (-1 : 𝕜) ≠ 0) t).mul (sX.pow L hm)).mul (sX.inv.pow L r3)).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2, show -(-1 * P.pow t (env "m") * P.pow t⁻¹ (env "m")) = 1 by linear_combination r4]
    generalize P.pow t (env "m") = W at m0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, t0, *]

theorem rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.conditions rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.body rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.result rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.integrals rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * P.pow v (env "m") * P.pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  obtain ⟨z1, z2⟩ := C.root_defined L
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (neg_ne_zero.2 one_ne_zero : (-1 : 𝕜) ≠ 0) t).mul (sX.pow L hm)).mul (sX.inv.pow L r3)).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2, show -(-1 * P.pow t (env "m") * P.pow t⁻¹ (env "m")) = 1 by linear_combination r4]
    generalize P.pow t (env "m") = W at m0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, t0, *]

theorem rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

/-- `(c + d x)^p = (c - a c x)^p` and `exp(2 p arctanh(1/(a x)))`: their product is a constant times `(1 + a x)^p`. -/
theorem rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_of_laws (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.conditions rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.body rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨hd, hn, hp1⟩ := hc
  obtain ⟨hp, w0, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have a0 := left_ne_zero_of_mul w0
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [h] at hd ⊢; linear_combination t * hd)
  have m0 : env "p" + 1 ≠ 0 := fun h => hp1 (by linear_combination h)
  have hd' : env "d" = -(env "a" * env "c") := by linear_combination hd
  have hn' : env "n" = 2 * env "p" := by rw [hn]; field_simp
  have dY := (F.inverse.hasDerivAt_arctanh _ hA).comp t ((by simpa using (hasDerivAt_id' t).const_mul (env "a") :
    HasDerivAt (fun v => env "a" * v) (env "a") t).fun_inv w0)
  have dl : HasDerivAt (fun v => 1 + env "a" * v) (env "a") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "a")).const_add 1
  have du : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have H := ((dl.fun_mul (L.hasDerivAt_pow_comp du (.inr hp))).fun_mul (L.hasDerivAt_exp_const_mul (n := env "n") dY)).mul_const
    (env "a" * (env "p" + 1))⁻¹
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨⟨hv, mul_ne_zero a0 m0⟩, rfl⟩⟩
  have e1 : P.pow (env "c" + env "d" * t) (env "p" + -1) =
      P.pow (env "c" + env "d" * t) (env "p") * (env "c" + env "d" * t)⁻¹ := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + -1) (-1) u0 (by push_cast; ring)
  have h1 := F.inverse.arctanh_ne _ hA
  have e2 : 1 + -(env "a" * t)⁻¹ ^ 2 = (env "a" * t + 1) * (env "a" * t + -1) * ((env "a" * t) ^ 2)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  rw [show 1 - (env "a" * t)⁻¹ ^ 2 = 1 + -(env "a" * t)⁻¹ ^ 2 by ring, e2] at h1
  have z0 := left_ne_zero_of_mul h1
  have z1 := left_ne_zero_of_mul z0
  have z2 := right_ne_zero_of_mul z0
  have e3 : env "c" + env "d" * t = -(env "c" * (env "a" * t + -1)) := by rw [hd']; ring
  clear H
  simp only [e1, e2, Function.comp_apply]
  generalize P.pow _ (env "p") = Q
  generalize I.exp _ = E
  rw [e3, hd', hn']
  generalize env "a" * t = w at w0 z1 z2 ⊢
  field_simp
  ring

theorem rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.heads rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.heads rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

/-- `c + d x = d x (1 + c/(d x))`, and `p` is an integer. -/
theorem rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.conditions rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.body rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.result rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨k, hk⟩, d0⟩ := hc
  obtain ⟨hU, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have p1 : ∀ z, P.pow z (env "p") = z ^ k := fun z => by rw [hk]; exact L.pow.pow_int z k
  have p2 : ∀ z, z ≠ 0 → P.powDefined z (env "p") := fun z h => by rw [hk]; exact L.pow.int_defined z k h
  have e : env "c" + env "d" * t = env "d" * (t * (1 + env "c" * (env "d" * t)⁻¹)) := by
    field_simp
    ring
  have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul (e ▸ L.pow.ne_zero _ _ hU))
  have q1 := p2 _ d0
  have q2 := p2 _ t0
  have q3 := p2 _ h1
  have q4 := mul_ne_zero d0 t0
  clear hk
  refine ⟨fun _ => 0, fun _ => P.pow (env "d") (env "p"), 0, fun v z => (zero_add _).symm, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, d0, t0, *]
  · simp [*]
  · beta_reduce
    simp only [p1]
    rw [e, mul_zpow, mul_zpow]
    ring

theorem rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_off_all_cuts

theorem rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [← s3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.conditions rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.body rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.result rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.integrals rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2, mul_assoc, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.heads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.heads], fun E _ => rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.heads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.heads], fun E _ => rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2, mul_assoc, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
