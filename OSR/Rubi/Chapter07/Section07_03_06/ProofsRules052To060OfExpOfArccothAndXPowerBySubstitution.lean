module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReciprocalLocalFactor
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ScaledConjugatePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: the substitution `y = 1/x` with a power of `1/x` in front of the integral

The factor in front, such as `(c x)^m (1/x)^m`, is constant only near each point.  Over ℂ the rules hold off the cut of `x`.  Over ℝ a
power of `1/x` has a value for `x > 0` only, unless the exponent is an integer; the forms `rule<n>_real_form` have powers of `|1/x|` and
hold for `x < 0` too. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- One of `1 + w` and `1 - w` for `d = a c` or `d = -a c`. -/
private theorem Section07_03_06.one_add_div_eq_one_add_or_sub_inv {F : Type} [Field F] {a c d t : F} (h : a ^ 2 * c ^ 2 + -1 * d ^ 2 = 0) (hU : c + d * t ≠ 0) (w0 : a * t ≠ 0) :
    d ≠ 0 ∧ (1 + c * (d * t)⁻¹ = 1 + (a * t)⁻¹ ∨ 1 + c * (d * t)⁻¹ = 1 + -(a * t)⁻¹) := by
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have hs : (a * c - d) * (a * c + d) = 0 := by linear_combination h
  have d0 : d ≠ 0 := fun hd => hU (by
    have hc : c = 0 := by simpa [hd, a0] using hs
    rw [hc, hd]
    ring)
  refine ⟨d0, (mul_eq_zero.1 hs).imp (fun h => ?_) fun h => ?_⟩
  · obtain rfl : d = a * c := by linear_combination -h
    have c0 := right_ne_zero_of_mul d0
    field_simp
  · obtain rfl : d = -(a * c) := by linear_combination h
    have c0 := right_ne_zero_of_mul (neg_ne_zero.1 d0)
    field_simp

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "c" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "c" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, e1, dA]
    simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "c" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "c" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA]
    have y1 := y0 (env "m")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  obtain ⟨d0, hV⟩ := Section07_03_06.one_add_div_eq_one_add_or_sub_inv hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) v0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "p")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "p") = W at y1 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "d") (env "p") * (PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨hp, d0⟩ := hc
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (.inl hp) d0 rfl u1
  obtain ⟨y1, y2⟩ := u3 _ (dY (env "m" + 2))
  rw [show env "m" + 2 + env "p" = env "m" + env "p" + 2 by ring] at y1 y2
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (HasLogarithmicDerivativeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, u2, y2, d3, eN, dA]
    have y1 := y0 (env "m")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]


/-- An integral monomial order requires no cut of the reciprocal coordinate. -/
def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder : CalculusRule :=
  { rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution with
    id := "integration.rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder"
    conditions := .int (.var "m") :: rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution.conditions
    offCutComplex := [] }

def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder.heads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "d") (env "p") * (PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionAtIntegralMonomialOrder, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  obtain ⟨hmZ, hp, d0⟩ := hc
  have sY := sX.inv
  have dY (q : ℂ) (hq : ∃ j : ℤ, q = j) : (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := by
    obtain ⟨j, rfl⟩ := hq
    exact L.pow.int_defined _ _ (inv_ne_zero t0)
  have dM := dY _ hmZ
  have dM2 := dY (env "m" + 2) (by obtain ⟨j, hj⟩ := hmZ; exact ⟨j + 2, by push_cast; rw [hj]⟩)
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m" + 2) =
      (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m") * (t ^ 2)⁻¹ := by
    have h : (PowerExtension.complexWithHeads E).powDefined t⁻¹ (2 : ℂ) := by
      simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
    rw [(L.alg.add _ _ _ dM h).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (.inl hp) d0 rfl u1
  obtain ⟨y1, y2⟩ := u3 _ dM2
  rw [show env "m" + 2 + env "p" = env "m" + env "p" + 2 by ring] at y1 y2
  have y0 := L.pow_ne dM
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (HasLogarithmicDerivativeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L dM)).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, d3, eN, dA]
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m") = W at y0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m" + env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨d0, hV⟩ := Section07_03_06.one_add_div_eq_one_add_or_sub_inv hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) v0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm : CalculusRule := {rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution with
  id := rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm` uses. -/
noncomputable def rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm.heads rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "c" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "c" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm : CalculusRule := {rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution with
  id := rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm` uses. -/
noncomputable def rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm.heads rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "c" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "c" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm : CalculusRule := {rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution with
  id := rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm` uses. -/
noncomputable def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm.heads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  obtain ⟨d0, hV⟩ := Section07_03_06.one_add_div_eq_one_add_or_sub_inv hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExtension.realWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) v0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "p")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "p") = W at y1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm : CalculusRule := {rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution with
  id := rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .add (.var "p") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm` uses. -/
noncomputable def rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "d") (env "p") * (PowerExtension.realWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨hp, d0⟩ := hc
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (.inl hp) d0 rfl u1
  have q2 : (PowerExtension.realWithHeads E).powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : (PowerExtension.realWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (HasLogarithmicDerivativeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, d3, eN, p2]
    have y1 := y0 (env "m")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm : CalculusRule := {rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution with
  id := rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.app2 .add (.var "m") (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.var "p")))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm` uses. -/
noncomputable def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m" + env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionRealForm, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨d0, hV⟩ := Section07_03_06.one_add_div_eq_one_add_or_sub_inv hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExtension.realWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) v0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

end OSR.Rubi
