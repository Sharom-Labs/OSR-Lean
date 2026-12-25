module

public import OSR.Rubi.C7.S7_3_3List.StatedLocallyConstantFactor
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: factors taken out of the integral over ℝ, with absolute values

Over ℝ a power has a value for a positive base only, unless the exponent is an integer.  The forms `listRule<n>_real_form` have `|x|`
for `x`, and hold wherever the integrand has a value. -/

namespace OSR.Rubi.S7_3_3List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- One of `1 + w` and `1 - w` for `d = a c` or `d = -a c`. -/
private theorem sign_choice {F : Type} [Field F] {a c d t : F} (h : a ^ 2 * c ^ 2 + -1 * d ^ 2 = 0) (d0 : d ≠ 0) (w0 : a * t ≠ 0) :
    1 + c * (d * t)⁻¹ = 1 + (a * t)⁻¹ ∨ 1 + c * (d * t)⁻¹ = 1 + -(a * t)⁻¹ := by
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have hs : (a * c - d) * (a * c + d) = 0 := by linear_combination h
  refine (mul_eq_zero.1 hs).imp (fun h => ?_) fun h => ?_
  · obtain rfl : d = a * c := by linear_combination -h
    have c0 := right_ne_zero_of_mul d0
    field_simp
  · obtain rfl : d = -(a * c) := by linear_combination h
    have c0 := right_ne_zero_of_mul (neg_ne_zero.1 d0)
    field_simp

/-- `|x|` for `x`. -/
def listRule38_real_form : CRule := {listRule38 with
  id := listRule38.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `listRule38_real_form` uses. -/
noncomputable def listRule38_real_form.heads : List OSR.HeadSem := []

theorem listRule38_real_form_v2fractional_real : CRule.HoldsFX listRule38_real_form.heads listRule38_real_form .real := by
  refine ⟨by simp [Supported, listRule38_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [listRule38_real_form, listRule38] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, c0, dz⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have eV : ∀ v, 1 + env "c" * v ^ 2 * (env "d")⁻¹ = 1 + -(env "a" * v) ^ 2 := fun v => by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
    field_simp
  have dZ : (PowerExt.realWith E).powDefined (1 + -(env "a" * t) ^ 2) (env "p") := (C.prod _).1
  have sZ : SlopeAt (fun v => 1 + -(env "a" * v) ^ 2) _ t := (SlopeAt.of_deriv (f := fun v => 1 + -1 * env "a" ^ 2 * v ^ 2)
    (hasDerivAt_quadratic _ _ _) (by
      rw [show 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 by ring]
      exact L.pow.ne_zero _ _ dZ)).congr (.of_forall fun v => by ring)
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have hm := L.deriv_mul_ratio (sX.abs E) sU sZ (dX (2 * env "p")) hU dZ (by ring)
  simp only [eV]
  have X1 := L.pow_ne (dX (2 * env "p"))
  have Z1 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + -(env "a" * v) ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hm, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "p") = Z at Z1 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def listRule37_real_form : CRule := {listRule37 with
  id := listRule37.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `listRule37_real_form` uses. -/
noncomputable def listRule37_real_form.heads : List OSR.HeadSem := []

theorem listRule37_real_form_v2fractional_real : CRule.HoldsFX listRule37_real_form.heads listRule37_real_form .real := by
  refine ⟨by simp [Supported, listRule37_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [listRule37_real_form, listRule37] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have dA := C.left (env "p")
  have dB : (PowerExt.realWith E).powDefined (1 + -1 * env "a" * t) (env "p") := by
    rw [show 1 + -1 * env "a" * t = 1 + -(env "a" * t) by ring]
    exact C.right _
  have A1 := L.pow_ne dA
  have B1 := L.pow_ne dB
  have dB2 := C.right (env "p")
  have B2 := L.pow_ne dB2
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd, h]; ring)
  have sA := slope_affine (L.pow.ne_zero _ _ dA)
  have sB := slope_affine (L.pow.ne_zero _ _ dB)
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul (sB.mul sA))).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have X1 := L.pow_ne (dX (2 * env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + -1 * env "a" * v) (env "p") * (PowerExt.realWith E).pow (1 + env "a" * v) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, ((((sX.abs E).pow L (dX (2 * env "p"))).mul (sU.pow L hU)).mul ((sB.pow L dB).mul (sA.pow L dA)).inv).deriv_zero (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + -1 * env "a" * t) (env "p") = Z at B1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "a" * t) (env "p") = W at A1 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def listRule54_real_form : CRule := {listRule54 with
  id := listRule54.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `listRule54_real_form` uses. -/
noncomputable def listRule54_real_form.heads : List OSR.HeadSem := []

theorem listRule54_real_form_v2fractional_real : CRule.HoldsFX listRule54_real_form.heads listRule54_real_form .real := by
  refine ⟨by simp [Supported, listRule54_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [listRule54_real_form, listRule54] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hd, dz, c0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have dV : (PowerExt.realWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) (env "p") := by
    rcases sign_choice hd dz w0 with h | h <;> rw [h]
    exacts [C.left _, C.right _]
  have V1 := L.pow_ne dV
  have X1 := L.pow_ne (dX (env "p"))
  have dw : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q0 := mul_ne_zero dz t0
  have sV := SlopeAt.of_deriv (((dw.fun_inv q0).const_mul (env "c")).const_add 1) (L.pow.ne_zero _ _ dV)
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const dz t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (env "p") * (PowerExt.realWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, ((sU.pow L hU).mul (((sX.abs E).pow L (dX (env "p"))).mul (sV.pow L dV)).inv).deriv_zero (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = Z at V1 ⊢
    field_simp
    ring

end OSR.Rubi.S7_3_3List
