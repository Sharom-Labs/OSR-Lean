module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRule032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem affine_sine_hypergeom_deriv (E : HeadInterpretation ℂ) {a b e f g m t : ℂ}
    (hD : a+b ≠ 0) (hK : b-a ≠ 0) (hf : f ≠ 0)
    (hm : ¬ IsNonpositiveInteger (m+1))
    (hC : (PowerExtension.complexWithHeads E).powDefined (g * Complex.cos (e+f*t)) (-(m+1)))
    (hA : (PowerExtension.complexWithHeads E).powDefined (a+b*Complex.sin (e+f*t)) m)
    (hcut : (b-a)*(1-Complex.sin (e+f*t))/((a+b)*(1+Complex.sin (e+f*t))) ∈ Complex.slitPlane) :
    let S := fun v => Complex.sin (e+f*v)
    let C := fun v => g * Complex.cos (e+f*v)
    let A := fun v => a+b*S v
    let Z := fun v => 2*A v/((a+b)*(1+S v))
    HasDerivAt (fun v => (g * C v ^ (-(m+1)-1) * (1-S v) * A v ^ (m+1) *
      ((b-a)*(1-S v)/((a+b)*(1+S v))) ^ (m/2) / (f*(a+b)*(m+1))) *
      hypergeometric2F1 (m+1) (m/2+1) (m+2) (Z v)) (C t ^ (-(m+1)) * A t ^ m) t := by
  dsimp only
  let S := fun v => Complex.sin (e+f*v)
  let c := fun v => Complex.cos (e+f*v)
  let C := fun v => g * c v
  let A := fun v => a+b*S v
  let D := fun v => 1+S v
  let Z := fun v => 2*A v/((a+b)*D v)
  let B := fun v => (b-a)*(1-S v)/((a+b)*D v)
  let Q := fun v => C v ^ (-(m+1)-1) * A v ^ m
  let Y := fun v => C v ^ (-(m+1)-1) * A v ^ (m+1) * D v
  let R := Q t * ((b-a)*f*c t)
  let zd := 2*(b-a)*f*c t/((a+b)*D t ^ 2)
  let K := PowerDerivativeLaws.complexWithHeads E
  have hC0 : C t ≠ 0 := K.ne_zero _ _ hC
  have hc0 : c t ≠ 0 := right_ne_zero_of_mul hC0
  have ha0 : A t ≠ 0 := K.ne_zero _ _ hA
  have hd0 : D t ≠ 0 := fun h => Complex.slitPlane_ne_zero hcut (by
    change B t = 0; simp [B, h])
  have hm0 : m+1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hm 0
  have hB0 : B t ≠ 0 := Complex.slitPlane_ne_zero hcut
  have hx : HasDerivAt (fun v => e+f*v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt S (c t*f) t := (Complex.hasDerivAt_sin _).comp t hx
  have dc : HasDerivAt C (g*(-S t*f)) t := ((Complex.hasDerivAt_cos _).comp t hx).const_mul g
  have da := (ds.const_mul b).const_add a
  have dd := ds.const_add 1
  have eB (v : ℂ) (hv : D v ≠ 0) : 1-Z v = B v := by
    dsimp only [Z, B, A, D] at *
    field_simp
    ring
  have eBD : B t * D t = (b-a)*(1-S t)/(a+b) := by dsimp only [B]; field_simp
  have hcs : c t ^ 2 = (1-S t)*D t := by
    unfold D
    linear_combination Complex.sin_sq_add_cos_sq (e+f*t)
  have htZ : HasDerivAt Z zd t := by
    refine (((da.const_mul 2).fun_div (dd.const_mul (a+b)) (mul_ne_zero hD hd0))).congr_deriv ?_
    dsimp only [zd, A, D] at *
    field_simp
    ring
  have hqY : Y t = Q t * A t * D t := by
    dsimp only [Y, Q]
    rw [Complex.cpow_add _ _ ha0, Complex.cpow_one]
    ring
  have hdzB : zd / (1-Z t) = 2*f/c t := by
    rw [eB t hd0]
    apply (div_eq_iff hB0).2
    dsimp only [zd]
    apply (mul_left_cancel₀ hd0)
    rw [show D t * ((2*f/c t) * B t) = (B t * D t) * (2*f/c t) by ring, eBD]
    field_simp
    linear_combination hcs
  have hy : HasDerivAt Y ((m+1)*R + (m/2+1)*(zd/(1-Z t))*Y t) t := by
    have d1 := K.hasDerivAt_comp_div (f := C) (K.defined_of_eq_add_int (q := -(m+1)-1) (-1) hC (by simp [sub_eq_add_neg])) dc
    have d2 := K.hasDerivAt_comp_div (f := A) (K.defined_of_eq_add_int (q := m+1) 1 hA (by simp)) da
    refine ((d1.fun_mul d2).fun_mul dd).congr_deriv ?_
    change ((-(m+1)-1) * C t ^ (-(m+1)-1) * (g*(-S t*f)) / C t * A t ^ (m+1) +
      C t ^ (-(m+1)-1) * ((m+1)*A t ^ (m+1)*(b*(c t*f))/A t))*D t +
      C t ^ (-(m+1)-1)*A t ^ (m+1)*(c t*f) = _
    rw [Complex.cpow_add _ _ ha0, Complex.cpow_one, hqY, hdzB]
    have hg : g ≠ 0 := left_ne_zero_of_mul hC0
    have hcd : c t / D t = (1-S t)/c t := by field_simp; simpa [mul_comm] using hcs
    have hbA : b/A t - 1/D t = (b-a)/(A t*D t) := by
      field_simp
      dsimp only [A, D]
      ring
    calc
      _ = Q t * A t * D t * (f * ((m+2)*S t/c t + (m+1)*b*c t/A t + c t/D t)) := by
        dsimp only [Q, C]
        field_simp [hg, hc0, ha0, hd0]
        ring
      _ = Q t * A t * D t * (f * ((m+2)/c t + (m+1)*(b/A t - 1/D t)*c t)) := by
        have hh : (m+2)*S t/c t + (m+1)*b*c t/A t + c t/D t =
            (m+2)/c t + (m+1)*(b/A t - 1/D t)*c t := by
          calc
            _ = (m+2)*S t/c t + (m+1)*b*c t/A t + (1-S t)/c t := by rw [hcd]
            _ = (m+2)/c t + (m+1)*(b/A t - 1/D t)*c t := by
              rw [show (m+1) * (b/A t - 1/D t) * c t = (m+1) * (b*c t/A t - c t/D t) by ring, hcd]
              ring
        rw [hh]
      _ = _ := by rw [hbA]; dsimp only [R]; field_simp; ring
  have hrel : Y t * zd = R * Z t := by
    rw [hqY]; dsimp only [zd, R, Z]; field_simp
  have hmain := hasDerivAt_normalized_mul_hypergeometric2F1_complex (p := -(m/2+1)) hm
    (by rw [eB t hd0]; exact hcut) htZ (by simpa only [neg_mul, sub_neg_eq_add] using hy) hrel
  have hconst : f*(b-a)*(m+1) ≠ 0 := mul_ne_zero (mul_ne_zero hf hK) hm0
  refine ((hmain.const_mul (g/(f*(b-a)*(m+1)))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hd : ContinuousAt D t := dd.continuousAt
    have hb : ContinuousAt B t := ((ds.const_sub 1).const_mul (b-a)).continuousAt.div
      (dd.const_mul (a+b)).continuousAt (mul_ne_zero hD hd0)
    filter_upwards [hd.eventually_ne hd0, hb.eventually_ne hB0] with v hdv hbv
    change (g*C v^(-(m+1)-1)*(1-S v)*A v^(m+1)*B v^(m/2)/(f*(a+b)*(m+1))) *
      hypergeometric2F1 (m+1) (m/2+1) (m+2) (Z v) = g / (f*(b-a)*(m+1)) *
      (Y v*(1-Z v)^(-(-(m/2+1))) * hypergeometric2F1 (m+1) (-(-(m/2+1))) (m+1+1) (Z v))
    rw [eB v hdv, neg_neg, show m+1+1=m+2 by ring, Complex.cpow_add _ _ hbv, Complex.cpow_one]
    have eBDv : D v * B v = (b-a)*(1-S v)/(a+b) := by dsimp only [B]; field_simp
    dsimp only [Y]
    calc
      _ = g / (f*(b-a)*(m+1)) * (C v^(-(m+1)-1) * A v^(m+1) * B v^(m/2) *
          ((b-a)*(1-S v)/(a+b)) * hypergeometric2F1 (m+1) (m/2+1) (m+2) (Z v)) := by field_simp
      _ = _ := by rw [← eBDv]; ring
  · rw [show -(m+1) = (-(m+1)-1)+1 by ring,
      Complex.cpow_add _ _ hC0, Complex.cpow_one]
    dsimp only [R, Q, C, A, c, S]
    field_simp

def affineSineHypergeometricCut : Expr :=
  let S := Expr.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
  .app2 .div (.app2 .mul (.app2 .sub (.var "b") (.var "a")) (.app2 .sub (.int 1) S))
    (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.int 1) S))

/-- Keep Rubi's hypergeometric result where its branch factor is off the cut
and the integral defining the hypergeometric head has no pole at its lower endpoint. -/
def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm with
    id := "integration.rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts"
    offCutComplex := [affineSineHypergeometricCut]
    conditions := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.conditions ++
      [.or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0))] }

noncomputable def rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads

private theorem affine_sine_denom_ne_zero {u : ℂ} (hc : Complex.cos u ≠ 0) : 1 + Complex.sin u ≠ 0 := by
  intro h
  have hs := Complex.sin_sq_add_cos_sq u
  have h' : Complex.sin u = -1 := by linear_combination h
  rw [h'] at hs
  exact (pow_ne_zero 2 hc) (by linear_combination hs)

private theorem affineSineHypergeometricCut_is_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF B hB => ?_
  simp only [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts, List.mem_singleton] at hB
  subst B
  have K := PowerDerivativeLaws.complexWithHeads E
  have hz := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have hf := hcs _ (List.mem_of_getElem? (i := 3) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hz hf
  have hD : env "a" + env "b" ≠ 0 := by
    intro h; exact hz (by linear_combination (env "a" - env "b") * h)
  have hK : env "b" - env "a" ≠ 0 := by
    intro h; exact hz (by linear_combination -(env "a" + env "b") * h)
  have hcos : ∀ᶠ v in 𝓝 t, Complex.cos (env "e"+env "f"*v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts,
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv
    exact right_ne_zero_of_mul (K.ne_zero _ _ hv.1)
  refine ⟨hcos.mono fun v hv => ?_, ?_⟩
  · simp [affineSineHypergeometricCut, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      mul_ne_zero hD (affine_sine_denom_ne_zero hv)]
  · refine ⟨fun v => -(2*(env "b"-env "a")*env "f"*Complex.cos (env "e"+env "f"*v)) /
        ((env "a"+env "b")*(1+Complex.sin (env "e"+env "f"*v))^2), ?_⟩
    filter_upwards [nhdsWithin_le_nhds hcos] with v hv
    have dx : HasDerivAt (fun v => env "e"+env "f"*v) (env "f") v := by
      simpa using ((hasDerivAt_id' v).const_mul (env "f")).const_add (env "e")
    have ds := (Complex.hasDerivAt_sin _).comp v dx
    have hd := affine_sine_denom_ne_zero hv
    refine ⟨?_, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hK) hf) hv))
      (mul_ne_zero hD (pow_ne_zero 2 hd))⟩
    simp only [affineSineHypergeometricCut, evalWithPowers, Function.update_self, Function.update_of_ne,
      String.reduceEq, not_false_eq_true, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Int.cast_one]
    refine (((ds.const_sub 1).const_mul (env "b" - env "a")).fun_div
      ((ds.const_add 1).const_mul (env "a" + env "b")) (mul_ne_zero hD hd)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring

/-- Instance: `a=1, b=2, g=f=1, e=x=0, m=1/2, p=-3/2`, with cut factor `1/3`. -/
theorem rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE =>
    ⟨affineSineHypergeometricCut_is_thin E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" R.conditions (undefinedOnBranchCutsOf R.body R.offCutComplex) R.result
  intro env hc t hF
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (l := rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads) (by simp [R,
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts.heads,
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm.heads]) hE
  have hn := hF.mono fun v hv =>
    (definedWithPowers_undefinedOnBranchCutsOf_complex (E := E) R.body R.offCutComplex
      (env := Function.update env "x" v)).1 hv
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    hypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane) a b c z := H.dom
  simp [R, rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts,
    rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm, affineSineHypergeometricCut,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    evalWithPowers_undefinedOnBranchCutsOf, intValue?_eq_some_iff, intValue?_neg_one_complex] at hc hn ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g,
    env "m" = m, env "p" = p at *
  obtain ⟨⟨_, hab⟩, hmp, -, hf, -, -, -, -, hm⟩ := hc
  have hD : a+b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hK : b-a ≠ 0 := fun h => hab (by linear_combination -(a+b)*h)
  have hM : ¬IsNonpositiveInteger (m+1) := by
    rintro ⟨n, he⟩
    rcases hm with hm | hm
    · exact hm (-n) (by push_cast; exact he)
    · have h := congrArg Complex.re he
      simp at h
      linarith [hm.2, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have hm0 : m+1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hM 0
  obtain rfl : p = -(m+1) := by linear_combination hmp
  obtain ⟨⟨hC, hA⟩, ⟨_, hD'⟩, hB⟩ := hn
  let S := fun v => Complex.sin (e+f*v)
  let D := fun v => 1+S v
  let A := fun v => a+b*S v
  let B := fun v => (b-a)*(1-S v)/((a+b)*D v)
  let z := fun v => 2*A v/((a+b)*D v)
  have eB (v : ℂ) : (b + -a)*(1 + -S v)*((D v)⁻¹*(a+b)⁻¹) = B v := by
    simp [B, sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev]
  have ez (v : ℂ) : 2*A v*((D v)⁻¹*(a+b)⁻¹) = z v := by simp [z, div_eq_mul_inv, mul_inv_rev]
  have ecut (v : ℂ) (h : D v ≠ 0) : 1-z v = B v := by
    dsimp only [z, B, D, A] at *
    field_simp
    ring
  have hd12 : ∀ᶠ v in 𝓝 t, ¬a+b=0 ∧ ¬1+Complex.sin (e+f*v)=0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((a+b)*(1+Complex.sin (e+f*v))) (-1) :=
    hD'.mono fun _ dh => .inl ⟨hD, dh⟩
  have hB' : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined
      ((b + -a)*(1 + -S v)*((D v)⁻¹*(a+b)⁻¹)) (m*2⁻¹) := by
    filter_upwards [hB] with v hv
    rw [eB]
    exact .inl hv
  have hGeo : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane)
      (m+1) (m*2⁻¹+1) (m+2) (2*A v*((D v)⁻¹*(a+b)⁻¹)) := by
    filter_upwards [hB, hD'] with v hv hdv
    rw [ez]
    exact .inr ⟨by ring, hM, .inl (show 1-z v ∈ Complex.slitPlane by rwa [ecut v hdv])⟩
  refine ⟨?_, ?_⟩
  · have hC' := hC.mono fun v hv => K.defined_of_eq_add_int (q := -(m+1) + -1) (-1) hv (by simp)
    have hA' := hA.mono fun v hv => K.defined_of_eq_add_int (q := m+1) 1 hv (by simp)
    repeat' first | assumption | apply And.intro
    exact .inl ⟨⟨hf,hD⟩,hm0⟩
  · have main := affine_sine_hypergeom_deriv E hD hK hf hM hC.self_of_nhds hA.self_of_nhds hB.self_of_nhds
    refine main.congr_of_eventuallyEq (.of_forall fun v => ?_)
    change g * (g * Complex.cos (e+f*v)) ^ (-(m+1) + -1) * (1 + -S v) * A v^(m+1) *
      ((b + -a)*(1 + -S v)*((D v)⁻¹*(a+b)⁻¹))^(m*2⁻¹) * ((m+1)⁻¹*((a+b)⁻¹*f⁻¹)) *
      hypergeometric2F1 (m+1) (m*2⁻¹+1) (m+2) (2*A v*((D v)⁻¹*(a+b)⁻¹)) =
      (g * (g * Complex.cos (e+f*v)) ^ (-(m+1)-1) * (1-S v) * A v^(m+1) * B v^(m/2) /
        (f*(a+b)*(m+1))) * hypergeometric2F1 (m+1) (m/2+1) (m+2) (z v)
    rw [eB, ez]
    simp only [sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev]

end OSR.Rubi
