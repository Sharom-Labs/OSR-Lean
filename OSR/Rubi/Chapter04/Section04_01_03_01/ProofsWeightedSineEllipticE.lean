module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules029To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRootFactors
import OSR.Toolkit.ThreeHalfPower
import OSR.Toolkit.ThreeHalves

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def weightedSineEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def weightedSineEllipticRatioCut (positive : Bool) : Expr :=
  let k := Expr.app1 .sin weightedSineEllipticArgument
  let a := Expr.var "c"
  let b := Expr.var "d"
  let c := Expr.var "a"
  let d := Expr.var "b"
  let n := Expr.app2 .sub (.app2 .mul b c) (.app2 .mul a d)
  let q := Expr.app2 .add c (.app2 .mul d k)
  if positive then .app2 .div (.app2 .mul n (.app2 .sub (.int 1) k)) (.app2 .mul (.app2 .add a b) q)
  else .app2 .div (.app2 .mul (.app1 .neg n) (.app2 .add (.int 1) k)) (.app2 .mul (.app2 .sub a b) q)

/-- The printed elliptic E primitive, off the pullbacks of its two varying square-root cuts. -/
def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm with
    id := "integration.rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "A")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1)))) (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .add (.var "c") (.var "d"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.int (-1))))])))
    offCutComplex := [weightedSineEllipticRatioCut true, weightedSineEllipticRatioCut false] }

noncomputable def rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm.heads

private theorem weighted_sine_elliptic_ratio_branch_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    K.pow_two, K.pow_neg_one, intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "c" = a, hb : env "d" = b, hc' : env "a" = c, hd : env "b" = d, he : env "e" = e,
    hf : env "f" = f at *
  obtain ⟨hn₀, hcd, hab, _, _, _, _, f0, _, _, _, _⟩ := hc
  have hn : b*c + -(a*d) ≠ 0 := fun h => hn₀ (by linear_combination -h)
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hq : ∀ᶠ v in 𝓝 t, c+d*Complex.sin (e+f*v) ≠ 0 := hF.1.1.mono fun v hv =>
    K.ne_zero _ _ (hv.resolve_left fun ⟨j,h,_⟩ => three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h))
  have hk := sine_hasNonzeroDerivativeNear (e := e) f0 t
  have h₁ : HasNonzeroDerivativeNear t (fun v => (1 - Complex.sin (e+f*v)) * (c+d*Complex.sin (e+f*v))⁻¹) := by
    refine hk.ratio (α := 1) (β := -1) ?_ hq |>.congr fun v => ?_
    · intro hh
      apply hcd
      linear_combination -(c-d)*hh
    · ring
  have h₂ : HasNonzeroDerivativeNear t (fun v => (1 + Complex.sin (e+f*v)) * (c+d*Complex.sin (e+f*v))⁻¹) := by
    refine hk.ratio (α := 1) (β := 1) ?_ hq |>.congr fun v => ?_
    · intro hh
      apply hcd
      linear_combination (c+d)*hh
    · ring
  simp only [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨hq.mono fun v hv => ?_, (h₁.const_mul (mul_ne_zero hn (inv_ne_zero hp))).congr fun v => ?_⟩
    · simp [weightedSineEllipticRatioCut, weightedSineEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hp]
    · simp [weightedSineEllipticRatioCut, weightedSineEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv]; ring
  · refine ⟨hq.mono fun v hv => ?_, (h₂.const_mul (neg_ne_zero.2 (mul_ne_zero hn (inv_ne_zero hm)))).congr fun v => ?_⟩
    · simp [weightedSineEllipticRatioCut, weightedSineEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hm,sub_eq_add_neg]
    · simp [weightedSineEllipticRatioCut, weightedSineEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv,sub_eq_add_neg]; ring

/-- Rubi's printed elliptic E formula over ℂ. At `a = 3`, `b = c = f = A = B = 1`,
`d = 2`, `e = x = 0` the two cut radicands are `5/9` and `5/3`. -/
theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_sine_elliptic_ratio_branch_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R, rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormAwayFromBranchCuts,
    rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm, weightedSineEllipticRatioCut, weightedSineEllipticArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg] at hc hF hC ⊢
  generalize env "A" = M, env "B" = M', env "c" = a, env "d" = b, env "a" = c, env "b" = d, env "e" = e, env "f" = f at *
  obtain ⟨hn₀, hcd, hab, hM, hpos, _, _, hf, _, _, _, _⟩ := hc
  subst M'
  have hn : b*c + -(a*d) ≠ 0 := fun h => hn₀ (by linear_combination -h)
  let n := b*c + -(a*d)
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hq : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hv : c + d ≠ 0 := fun h => hcd (by linear_combination (c-d)*h)
  have hx : c + -d ≠ 0 := fun h => hcd (by linear_combination (c+d)*h)
  let u := fun v => e+f*v
  let k := fun v => Complex.sin (u v)
  let A := fun v => a+b*k v
  let B := fun v => c+d*k v
  let C := fun v => Complex.cos (u v)
  let R₀ := (c+d)*(a+b)⁻¹
  let r := ComplexFunctions.sqrt R₀
  let m := (a+b)*(c + -d)*((c+d)⁻¹*(a + -b)⁻¹)
  let W := fun v => R₀ * A v * (B v)⁻¹
  let w := fun v => r * ComplexFunctions.sqrt (A v) * (ComplexFunctions.sqrt (B v))⁻¹
  let P := fun v => 2 * B v * (f * n * r * C v)⁻¹
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hR : R₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl (by simpa [R₀, Complex.mul_re, Complex.inv_re, Complex.inv_im, add_comm, div_eq_mul_inv] using hpos.2.2))
  have hr : r ≠ 0 := complex_sqrt_ne_zero hR
  have hB : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (B v) (3 * 2⁻¹) :=
    hF.1.1.mono fun _ hv => hv.resolve_left fun ⟨j,h,_⟩ => three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h)
  have hAB : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2,hB,hF.2] with v ha hb hab'
    have hb' := (pow_three_halves_eq_mul_root_of_powDefined L hb).1
    have hb0 := K.ne_zero _ _ hb
    have hnz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hab'.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero ha (right_ne_zero_of_mul hnz), mem_slitPlane_of_rootDefined hb' hb0⟩
  have ha0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.1
  have hb0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.2
  have hsA := complex_sqrt_ne_zero hAB.self_of_nhds.1
  have hsB := complex_sqrt_ne_zero hAB.self_of_nhds.2
  have hw (v : ℂ) : w v ^ 2 = W v := by simp [w,W,r,mul_pow,inv_pow,sq]
  have h₁ (v : ℂ) (hb : B v ≠ 0) : n*(1 + -k v)*((B v)⁻¹*(a+b)⁻¹) = 1 - W v := by
    dsimp [n,k,W,R₀,A,B] at hb ⊢
    field_simp; ring
  have h₂ (v : ℂ) (hb : B v ≠ 0) : -n*(1 + k v)*((B v)⁻¹*(a + -b)⁻¹) = 1 - m*W v := by
    dsimp [n,k,W,m,R₀,A,B] at hb ⊢
    field_simp; ring
  have cuts : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2,hAB] with v h1 h2 h3
    exact ⟨h₁ v (Complex.slitPlane_ne_zero h3.2) ▸ h1, h₂ v (Complex.slitPlane_ne_zero h3.2) ▸ (by simpa [n,k,u,B, neg_add] using h2)⟩
  have hcos : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by
    filter_upwards [cuts,hAB] with v hv hv' hc
    have hcb := Complex.slitPlane_ne_zero hv'.2
    have hsq : k v ^ 2 = 1 := by simpa [C,k,hc] using Complex.sin_sq_add_cos_sq (u v)
    apply mul_ne_zero (Complex.slitPlane_ne_zero hv.1) (Complex.slitPlane_ne_zero hv.2)
    rw [← h₁ v hcb, ← h₂ v hcb]
    linear_combination n^2*((B v)⁻¹)^2*(a+b)⁻¹*(a + -b)⁻¹ * hsq
  have ht : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add e
  have dk : HasDerivAt k (C t*f) t := by simpa only [Function.comp_def, k, C] using (Complex.hasDerivAt_sin _).comp t ht
  have da := (dk.const_mul b).const_add a
  have db := (dk.const_mul d).const_add c
  have dc : DifferentiableAt ℂ C t := Complex.differentiableAt_cos.comp t ht.differentiableAt
  have dw : DifferentiableAt ℂ w t :=
    ((complex_sqrt_differentiable hAB.self_of_nhds.1 da.differentiableAt).const_mul r).fun_mul
      ((complex_sqrt_differentiable hAB.self_of_nhds.2 db.differentiableAt).inv hsB)
  have dP : DifferentiableAt ℂ P t := (db.differentiableAt.const_mul 2).fun_mul
    ((dc.const_mul (f*n*r)).inv (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn) hr) hcos.self_of_nhds))
  have dW : HasDerivAt W (R₀*n*(C t*f)*((B t)^2)⁻¹) t := by
    refine ((da.const_mul R₀).fun_mul (db.fun_inv hb0)).congr_deriv ?_
    change R₀ * (b * (C t*f)) * (B t)⁻¹ + R₀ * A t * (-(d*(C t*f))/(B t)^2) = _
    field_simp [hb0]
    dsimp [n,A,B]
    ring
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v)) = -4*(f^2*r^2*(a+b)*(a + -b))⁻¹ := by
    filter_upwards [cuts,hAB,hcos] with v h1 hv hc
    refine ⟨h1.1,h1.2,?_⟩
    have hb := Complex.slitPlane_ne_zero hv.2
    rw [← h₁ v hb, ← h₂ v hb]
    simp only [P,mul_pow,inv_pow]
    field_simp [hf,hn,hr,hc,hb,hp,hq]
    have h := Complex.sin_sq_add_cos_sq (u v)
    change k v ^ 2 + C v ^ 2 = 1 at h
    have hn' : b*c-a*d ≠ 0 := by simpa only [sub_eq_add_neg] using hn
    have hN := mul_inv_cancel₀ hn'
    linear_combination (4*k v^2-4)*hN + 4*h
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_e_with_root_factors E dP
    (mul_ne_zero (mul_ne_zero (by norm_num) hb0)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn) hr) hcos.self_of_nhds)))
    dw (mul_ne_zero (mul_ne_zero hr hsA) (inv_ne_zero hsB)) hw dW hconst
  have hm' : (c + -d)*(a+b)*((a + -b)⁻¹*(c+d)⁻¹) = m := by dsimp only [m]; ring
  have hn₁ : d*a + -(c*b) = -n := by dsimp [n]; ring
  have hn₂ : c*b + -(d*a) = n := by dsimp [n]; ring
  have hn₃ : a*d + -(b*c) = -n := by dsimp [n]; ring
  let T := -M*(a + -b)*n⁻¹
  have hmain := hder.const_mul T
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact .inl hR | exact .inl hp | exact .inl ⟨hv,hq⟩ |
      exact hcos.mono (fun _ hh => .inl ⟨⟨⟨hf,hn₀⟩,hr⟩,hh⟩) |
      exact hAB.mono (fun _ hh => .inl ⟨hp,Complex.slitPlane_ne_zero hh.2⟩) |
      exact hAB.mono (fun _ hh => .inl ⟨hq,Complex.slitPlane_ne_zero hh.2⟩) | exact hAB.mono (fun v hv => .inl hv.1) |
      exact hAB.mono (fun v hv => .inl hv.2) | exact hAB.mono (fun v hv => .inl (complex_sqrt_ne_zero hv.2)) |
      exact hC.1.mono (fun v hv => .inl (by simpa only [hn₂] using hv)) |
      exact hC.2.mono (fun v hv => .inl (by simpa only [hn₁,hn₃] using hv)) |
      exact (by simpa only [hm'] using hdom) |
      exact cuts.mono (fun v hv => by change 1-w v^2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hmain.congr_deriv ?_).congr_of_eventuallyEq (hAB.mono fun v hv => ?_)
    · have hb := (pow_three_halves_eq_mul_root_of_powDefined L hB.self_of_nhds).2.2.2
      change (B t) ^ (3 * 2⁻¹ : ℂ) = B t * ComplexFunctions.sqrt (B t) at hb
      change T*(P t * ((R₀*n*(C t*f)*((B t)^2)⁻¹)/(2*w t))*(1-m*W t)) =
        (M+M*k t)*((ComplexFunctions.sqrt (A t))⁻¹*((B t) ^ (3 * 2⁻¹ : ℂ))⁻¹)
      rw [hb, ← h₂ t hb0]
      dsimp only [T,P,w]
      field_simp [hf,hn,hr,hcos.self_of_nhds,hb0,hsA,hsB,hq]
      rw [sq, ← show r^2 = R₀ from sq _]
      field_simp [show n ≠ 0 from hn]
    · dsimp only
      have hb := Complex.slitPlane_ne_zero hv.2
      rw [← h₁ v hb, ← h₂ v hb]
      dsimp only [T,P,w,r,R₀,n,m,A,B,k,u,C]
      simp only [mul_inv]
      rw [hm',hn₁,hn₂,neg_sq]
      dsimp only [n,m]
      simp only [pow_two,mul_inv]
      ring

end OSR.Rubi
