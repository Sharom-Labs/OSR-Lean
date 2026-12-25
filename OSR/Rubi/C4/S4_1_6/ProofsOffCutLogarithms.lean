module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_6.StatedOffCutLogarithms
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: logarithms of a + b cos(d + e x) + c sin(d + e x), off the branch cut -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule21_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule21_offCut.conditions rule21_offCut.body rule21_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule21_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule21_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (Interp.complex.withExt E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rule21_offCut]⟩

theorem rule21_offCut_v2fractional_complex : CRule.HoldsFX rule21_offCut.heads rule21_offCut .complex := by
  refine ⟨by simp [Supported, rule21_offCut.heads], fun E hE => ⟨rule21_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule21_offCut.conditions (cutAway rule21_offCut.body rule21_offCut.offCutComplex) rule21_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  simp [rule21_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B, env "C" = C at *
  generalize (Interp.complex.withExt E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).lnDefined (κ * (a + b * (Interp.complex.withExt E).cos (d + e * v) + c * (Interp.complex.withExt E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - b * B - c * C) / (2 * a ^ 2))).add (hc.const_mul ((-(b * B + c * C) / (2 * a * b * c * e)) * (b)))).add (hs.const_mul ((-(b * B + c * C) / (2 * a * b * c * e)) * (-c)))).add (hl'.const_mul ((a ^ 2 * (b * B - c * C) - 2 * a * A * b ^ 2 + b ^ 2 * (b * B + c * C)) / (2 * a ^ 2 * b * c * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (Interp.complex.withExt E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*b*s + B*a*b*k*s - B*b^2*s + C*a*b*k^2 + C*a*b*s^2 - C*a*b + C*a*c*k*s - C*b*c*s) / ((2 * a ^ 2 * b * c) * (a + b * k + c * s))) * h1 + ((B*a*b^2*c - C*a*b^3) / ((2 * a ^ 2 * b * c) * (a + b * k + c * s))) * q

theorem rule22_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule22_offCut.conditions rule22_offCut.body rule22_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule22_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule22_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (Interp.complex.withExt E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rule22_offCut]⟩

theorem rule22_offCut_v2fractional_complex : CRule.HoldsFX rule22_offCut.heads rule22_offCut .complex := by
  refine ⟨by simp [Supported, rule22_offCut.heads], fun E hE => ⟨rule22_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule22_offCut.conditions (cutAway rule22_offCut.body rule22_offCut.offCutComplex) rule22_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  simp [rule22_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  generalize (Interp.complex.withExt E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).lnDefined (κ * (a + b * (Interp.complex.withExt E).cos (d + e * v) + c * (Interp.complex.withExt E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - c * C) / (2 * a ^ 2))).add (hc.const_mul ((C / (2 * a * b * e)) * (-b)))).add (hs.const_mul ((C / (2 * a * b * e)) * (c)))).add (hl'.const_mul ((-a ^ 2 * C + 2 * a * c * A + b ^ 2 * C) / (2 * a ^ 2 * b * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (Interp.complex.withExt E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*k + C*a*k*s - C*b*s) / ((2 * a ^ 2 * b) * (a + b * k + c * s))) * h1 + ((C*a*b*c) / ((2 * a ^ 2 * b) * (a + b * k + c * s))) * q

theorem rule23_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule23_offCut.conditions rule23_offCut.body rule23_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule23_offCut] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule23_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (Interp.complex.withExt E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rule23_offCut]⟩

theorem rule23_offCut_v2fractional_complex : CRule.HoldsFX rule23_offCut.heads rule23_offCut .complex := by
  refine ⟨by simp [Supported, rule23_offCut.heads], fun E hE => ⟨rule23_offCut_cut E, ?_⟩⟩
  change AntiderivHoldsUnderF _ _ "x" rule23_offCut.conditions (cutAway rule23_offCut.body rule23_offCut.offCutComplex) rule23_offCut.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  simp [rule23_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  generalize (Interp.complex.withExt E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).lnDefined (κ * (a + b * (Interp.complex.withExt E).cos (d + e * v) + c * (Interp.complex.withExt E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - b * B) / (2 * a ^ 2))).add (hc.const_mul ((B / (2 * a * c * e)) * (-b)))).add (hs.const_mul ((B / (2 * a * c * e)) * (c)))).add (hl'.const_mul ((a ^ 2 * B - 2 * a * b * A + b ^ 2 * B) / (2 * a ^ 2 * c * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (Interp.complex.withExt E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (Interp.complex.withExt E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*s + B*a*k*s - B*b*s) / ((2 * a ^ 2 * c) * (a + b * k + c * s))) * h1 + ((B*a*b*c) / ((2 * a ^ 2 * c) * (a + b * k + c * s))) * q

end OSR.Rubi.S4_1_6
