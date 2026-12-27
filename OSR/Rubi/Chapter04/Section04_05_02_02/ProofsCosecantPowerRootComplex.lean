module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexTrigRadicand
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A nonconstant analytic radicand maps a neighborhood of a zero to a neighborhood
of zero, which cannot avoid the negative real axis. -/
private theorem complex_affine_csc_radicand_ne_zero (E : HeadInterpretation ℂ) {c d e f t : ℂ}
    (hd : d ≠ 0) (hf : f ≠ 0) (hs : Complex.sin (e+f*t) ≠ 0)
    (hR : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
      (c + d * (Complex.sin (e+f*v))⁻¹) 2) : c + d * (Complex.sin (e+f*t))⁻¹ ≠ 0 := by
  let S := fun v => Complex.sin (e+f*v)
  let V := fun v => c + d * (S v)⁻¹
  have hS : AnalyticAt ℂ S t := Complex.analyticAt_sin.comp (by fun_prop)
  have hV : AnalyticAt ℂ V t := analyticAt_const.add (analyticAt_const.mul (hS.inv hs))
  refine complex_radicand_ne_zero_of_defined_near E (V := V) hV ?_ hR
  intro h
  refine sine_affine_not_locally_constant (e := e) hf (h.mono fun v hv => ?_)
  change c + d * (S v)⁻¹ = c + d * (S t)⁻¹ at hv
  exact inv_injective (mul_left_cancel₀ hd (add_left_cancel hv))

/-- The printed formula over ℂ. Instance: `a=b=d=f=1, c=-1, e=π/6, m=1/2, x=0`. -/
theorem rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_complex :
    rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let E : HeadInterpretation ℂ := FieldInterpretation.complex.ext
  let I := FieldInterpretation.complex
  let P := PowerExtension.complex
  let L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  slope_values [rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨habcd, hab, hm, hf, ha, hb, -, hc, hd⟩ := hc
  have hm' : 2*m+1 ≠ 0 := fun h => hm (by linear_combination h / 2)
  let S := fun v => I.fn .csc (e+f*v)
  let W := fun v => I.fn .cot (e+f*v)
  let U := fun v => a + b * S v
  let V := fun v => c + d * S v
  let R := fun v => I.root (V v) 2
  let X := fun v => P.pow (U v) m
  have hbd : b*d = -a*c := by
    apply mul_left_cancel₀ ha
    linear_combination b * habcd + c * hab
  have hv0 (x : ℂ) (h : ∀ᶠ v in 𝓝 x, I.fnDefined .csc (e+f*v) ∧ I.rootDefined (V v) 2) : V x ≠ 0 := by
    have hs := L.fn.csc_ne _ h.self_of_nhds.1
    have H := complex_affine_csc_radicand_ne_zero E hd hf hs (h.mono fun v hv => by
      have h2 := hv.2
      dsimp [V, S] at h2
      rw [L.fn.csc_eq] at h2
      exact h2)
    change c + d * FieldInterpretation.complex.fn .csc (e+f*x) ≠ 0
    rw [L.fn.csc_eq]
    exact H
  have hVr := hF.mono fun v hv => hv.2
  have v0 := hv0 t hVr
  have ⟨hs, _, hu⟩ := hF.self_of_nhds.1
  have hV := hVr.self_of_nhds.2
  have u0 : U t ≠ 0 := L.pow.ne_zero _ _ hu
  have r2 := L.root_sq _ hV
  have dl : HasDerivAt (fun v => e + f*v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds := (FunctionHasDerivativeAt.csc L.fn hs rfl).1.comp t dl
  have dw := (FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ hs)) rfl).1.comp t dl
  have ds' : HasDerivAt S (-(S t * W t) * f) t := ds
  have hsw : W t ^ 2 = S t ^ 2 - 1 := by
    have hs0 := L.fn.csc_ne _ hs
    have hsc := L.fn.sq (e+f*t)
    dsimp only [S, W]
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination hsc
  have dw' : HasDerivAt W (-(S t ^ 2)*f) t := dw.congr_deriv (by rw [hsw]; ring)
  have hp : U t * V t = -(a*c)*W t ^ 2 := by
    dsimp only [U, V]
    linear_combination S t * habcd + S t ^ 2 * hbd + a*c*hsw
  have hsum : d * U t + b * V t = -2*a*c*S t := by
    dsimp only [U, V]
    linear_combination habcd + 2*S t*hbd
  have dX := (HasLogarithmicDerivativeAt.of_deriv ((ds'.const_mul b).const_add a) u0) |>.pow L hu
  have dR := (HasLogarithmicDerivativeAt.of_deriv ((ds'.const_mul d).const_add c) v0) |>.root L hV
  let K := 2*a*c*(b*f*(2*m+1))⁻¹
  refine ⟨fun v => K * (W v * (X v * (R v)⁻¹)), S t * X t * R t, ?_, rfl, ?_⟩
  · apply ((dw'.fun_mul (dX.2.fun_mul dR.inv.2)).const_mul K).congr_deriv
    change K * (-(S t ^ 2) * f * (X t * (R t)⁻¹) + W t *
      (X t * (m * (b * (-(S t * W t) * f) * (U t)⁻¹)) * (R t)⁻¹ +
        X t * ((R t)⁻¹ * -(2⁻¹ * (d * (-(S t * W t) * f) * (V t)⁻¹))))) = S t * X t * R t
    have r0 : R t ≠ 0 := dR.1
    have hrr : R t ^ 2 = V t := r2
    generalize U t = u, V t = v, R t = r at u0 v0 r0 hp hsum hrr ⊢
    have hw2 : W t ^ 2 = -(u * v) / (a*c) := by
      field_simp
      linear_combination hp
    calc
      _ = K * (X t * r⁻¹) * (f * S t *
          (-S t - m*b*(W t ^ 2)*u⁻¹ + 2⁻¹*d*(W t ^ 2)*v⁻¹)) := by ring
      _ = K * (X t * r⁻¹) * (f * S t * ((m+2⁻¹)*b*v/(a*c))) := by
        rw [hw2]
        apply congrArg (fun z : ℂ => K * (X t * r⁻¹) * (f * S t * z))
        field_simp [u0, v0]
        linear_combination -hsum
      _ = S t * X t * r := by
        dsimp only [K]
        field_simp [r0]
        rw [← hrr]; ring
  · filter_upwards [hF.eventually_nhds] with v hv
    have h1 := hv.self_of_nhds
    have hv' := hv0 v (hv.mono fun w hw => hw.2)
    have r' := (L.root_sq_eq_and_root_ne_zero ⟨h1.2.2, hv'⟩).2.2.2
    refine ⟨⟨⟨L.fn.cot_of _ (L.fn.csc_ne _ h1.1.1), h1.1.2⟩, h1.2, mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) hm') r'⟩, ?_⟩
    dsimp only [K, S, W, X, R, U, V]
    rw [mul_inv]
    ring

end OSR.Rubi
