module

public import OSR.RubiExtension.Toolkit.ComplexLegendreEndpoint
public import OSR.RubiExtension.Toolkit.ComplexCubicTranslation
import OSR.RubiExtension.Toolkit.CubicRationalDescent
import OSR.RubiExtension.Toolkit.RationalIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Re-centering to the signed endpoint on a split complex cubic -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial OSR.FractionalPower
open scoped BigOperators

private theorem rational_germ_affine {a d : ℂ} {f : ℂ → ℂ} (hf : RationalGerm a f) :
    RationalGerm 0 (fun u => f (a+d*u)) := by
  obtain ⟨N,D,hD,hf⟩ := hf
  let L := C a+C d*X
  have hL (u : ℂ) : L.eval u = a+d*u := by simp [L]
  have hcont : ContinuousAt (fun u : ℂ => a+d*u) 0 := by fun_prop
  have hlim : Tendsto (fun u : ℂ => a+d*u) (𝓝 0) (𝓝 a) := by simpa using hcont.tendsto
  refine ⟨N.comp L,D.comp L,by simpa [eval_comp,hL] using hD,?_⟩
  exact (hlim.eventually hf).mono fun u h => by simpa only [eval_comp,hL] using h

/-- Factor only the denominator of a regular rational germ. Every factor
is nonzero at the signed endpoint, independently of where its roots lie. -/
private theorem complex_legendre_rational_near_zero {k : ℂ} {f : ℂ → ℂ}
    (hk₀ : k ≠ 0) (hk₁ : k ≠ 1) (hf : RationalGerm 0 f) :
    ∃ (s : Finset ℂ) (B : ℂ → ℂ) (a b : ℂ) (r : ℂ → ℂ),
      ∀ᶠ w in 𝓝 0, HasDerivAt (complexSignedLegendrePrimitive s id r k B a b)
        (f (w^2)/(ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-k*w^2))) w := by
  classical
  obtain ⟨N,D,hD,he⟩ := hf
  have hD₀ : D ≠ 0 := fun h => hD (by simp [h])
  let s := D.roots.toFinset
  let n (v : ℂ) := D.roots.count v
  have hr (v : ℂ) (hv : v ∈ s) : v ≠ 0 := by
    rintro rfl
    exact hD ((mem_roots hD₀).mp (Multiset.mem_toFinset.mp hv))
  obtain ⟨B,a,b,r,_,_,hd⟩ := complex_legendre_hermite_near_zero s id hk₀ hk₁
    (fun _ _ _ _ h => h) hr n (C D.leadingCoeff⁻¹*N)
  have hs : Tendsto (fun w : ℂ => w^2) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℂ => w^2) 0 := continuousAt_id.pow 2
    simpa using hc.tendsto
  refine ⟨s,B,a,b,r,?_⟩
  filter_upwards [hd,hs.eventually he] with w hw hew
  refine hw.congr_deriv ?_
  have hfac := (IsAlgClosed.splits D).eval_eq_prod_roots (w^2)
  rw [Finset.prod_multiset_map_count] at hfac
  have hfac' : D.eval (w^2) = D.leadingCoeff*(∏ v ∈ s, (w^2-v)^n v) := hfac
  rw [hew,hfac',eval_mul,eval_C,div_eq_mul_inv (N.eval (w^2)),mul_inv]
  simp only [id_eq,div_eq_mul_inv]
  ring

private noncomputable abbrev signedLegendreScale (k u : ℂ) : ℂ :=
  ComplexFunctions.sqrt (1-u)*ComplexFunctions.sqrt (1-k*u)

private theorem signed_legendre_scale_differentiable {k u : ℂ}
    (h₁ : 1-u ∈ Complex.slitPlane) (h₂ : 1-k*u ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (signedLegendreScale k) u := by
  have h := hasStrictDerivAt_id u
  exact (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (h.const_sub 1) h₁).hasDerivAt.differentiableAt.mul
    (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp ((h.const_mul k).const_sub 1) h₂).hasDerivAt.differentiableAt

private theorem signed_legendre_scale_sq (k u : ℂ) : (signedLegendreScale k u)^2 = (1-u)*(1-k*u) := by
  rw [mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,OSR.SymbolicDerivative.FnC.sqrt_sq]

private theorem monic_cubic_legendre_identity {A B C o p q t : ℂ} (hop : o ≠ p) (hoq : o ≠ q)
    (hP : ∀ u, monicCubic A B C u = (u-o)*(u-p)*(u-q)) :
    let d := p-o
    let k := d/(q-o)
    let u := (t-o)/d
    monicCubic A B C t = (d^2*(q-o))*(u*(1-u)*(1-k*u)) := by
  intro d k u
  rw [hP]
  dsimp [d,k,u]
  field_simp [sub_ne_zero.mpr hop.symm,sub_ne_zero.mpr hoq.symm]
  ring

private theorem monic_cubic_legendre_slope {A B C o p q : ℂ}
    (hP : ∀ u, monicCubic A B C u = (u-o)*(u-p)*(u-q)) :
    monicCubicSlope A B o = (p-o)*(q-o) := by
  have h := hasDerivAt_id o
  have h₁ : HasDerivAt (monicCubic A B C) (monicCubicSlope A B o) o := by
    refine ((((h.fun_pow 3).add ((h.fun_pow 2).const_mul A)).add (h.const_mul B)).add_const C).congr_deriv ?_
    simp only [id_eq]
    ring
  have h₂ : HasDerivAt (monicCubic A B C) ((p-o)*(q-o)) o := by
    refine (((h.sub_const o).fun_mul (h.sub_const p) |>.fun_mul (h.sub_const q)).congr_of_eventuallyEq
      (.of_forall hP)).congr_deriv ?_
    simp only [id_eq,sub_self,zero_mul,mul_zero,add_zero,one_mul]
    ring
  exact h₁.unique h₂

/-- The signed amplitude coordinate is regular even at the image branch.
Its derivative is the cubic differential times the nonsingular Legendre
scale. The identity is on a whole neighborhood of the original point. -/
private theorem complex_cubic_center_coordinates {A B C b d o p q t : ℂ} {Y : ℂ → ℂ}
    (hop : o ≠ p) (hoq : o ≠ q) (hP : ∀ u, monicCubic A B C u = (u-o)*(u-p)*(u-q))
    (ht : t ≠ b) (hy : Y t ≠ 0) (hb : d^2 = monicCubic A B C b)
    (hY : ∀ᶠ u in 𝓝 t, HasDerivAt Y (monicCubicSlope A B u/(2*Y u)) u)
    (hSq : ∀ᶠ u in 𝓝 t, Y u^2 = monicCubic A B C u)
    (ho : cubicSecantX A b d t (Y t) = o) :
    let V (u : ℂ) := cubicSecantX A b d u (Y u)
    let Z (u : ℂ) := cubicSecantY A b d u (Y u)
    let δ := p-o
    let k := δ/(q-o)
    let L := ComplexFunctions.sqrt (δ^2*(q-o))
    let U (u : ℂ) := (V u-o)/δ
    let W (u : ℂ) := Z u/(L*signedLegendreScale k (U u))
    (∀ᶠ u in 𝓝 t, (W u)^2 = U u) ∧
      (∀ᶠ u in 𝓝 t, HasDerivAt V (Z u/Y u) u ∧
        HasDerivAt W (L*signedLegendreScale k (U u)/(2*δ*Y u)) u) := by
  intro V Z δ k L U W
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hop.symm
  have hL₂ : L^2 = δ^2*(q-o) := OSR.SymbolicDerivative.FnC.sqrt_sq _
  have hL : L ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hL₂ ▸
    mul_ne_zero (pow_ne_zero 2 hδ) (sub_ne_zero.mpr hoq.symm))
  have hreg : ∀ᶠ u in 𝓝 t, u ≠ b ∧ Y u ≠ 0 :=
    (continuousAt_id.eventually_ne ht).and (hY.self_of_nhds.continuousAt.eventually_ne hy)
  have hd : ∀ᶠ u in 𝓝 t, HasDerivAt V (Z u/Y u) u ∧
      HasDerivAt Z (monicCubicSlope A B (V u)/(2*Y u)) u := by
    filter_upwards [hreg,hY,hSq] with u hu hYu hSu
    exact monic_cubic_secant_deriv hu.1 hu.2 hb hSu hYu
  have hU : U t = 0 := by change (V t-o)/δ = 0; rw [show V t = o from ho,sub_self,zero_div]
  have hUc : ContinuousAt U t := (hd.self_of_nhds.1.continuousAt.sub_const o).div_const δ
  have hsl : ∀ᶠ u in 𝓝 t, 1-U u ∈ Complex.slitPlane ∧ 1-k*U u ∈ Complex.slitPlane := by
    have h₁ := (continuousAt_const (y := (1 : ℂ))).sub hUc
    have h₂ := (continuousAt_const (y := (1 : ℂ))).sub (hUc.const_mul k)
    have e₁ : ∀ᶠ u in 𝓝 t, 1-U u ∈ Complex.slitPlane :=
      h₁ (Complex.isOpen_slitPlane.mem_nhds (by simp [hU,Complex.mem_slitPlane_iff]))
    have e₂ : ∀ᶠ u in 𝓝 t, 1-k*U u ∈ Complex.slitPlane :=
      h₂ (Complex.isOpen_slitPlane.mem_nhds (by simp [hU,Complex.mem_slitPlane_iff]))
    exact e₁.and e₂
  have hS₀ : ∀ᶠ u in 𝓝 t, signedLegendreScale k (U u) ≠ 0 := hsl.mono fun _ h =>
    mul_ne_zero (OSR.SymbolicDerivative.FnC.sqrt_ne_zero h.1) (OSR.SymbolicDerivative.FnC.sqrt_ne_zero h.2)
  have hsq : ∀ᶠ u in 𝓝 t, W u^2 = U u := by
    filter_upwards [hreg,hSq,hS₀] with u hru hu hs
    have he := (monic_cubic_secant hru.1 hb hu).1
    change Z u^2 = monicCubic A B C (V u) at he
    change (Z u/(L*signedLegendreScale k (U u)))^2 = U u
    rw [div_pow,mul_pow,he,monic_cubic_legendre_identity hop hoq hP]
    change (δ^2*(q-o))*(U u*(1-U u)*(1-k*U u))/(L^2*(signedLegendreScale k (U u))^2) = _
    rw [← hL₂,mul_assoc (U u),← signed_legendre_scale_sq]
    rw [show L^2*(U u*(signedLegendreScale k (U u))^2) = U u*(L^2*(signedLegendreScale k (U u))^2) by ring]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 hL) (pow_ne_zero 2 hs))
  refine ⟨hsq,?_⟩
  filter_upwards [hreg,hd,hS₀,hsl,eventually_eventually_nhds.mpr hsq] with u hru hdu hs hsu hsq_u
  have hud : HasDerivAt U ((Z u/Y u)/δ) u := (hdu.1.sub_const o).div_const δ
  have hSd : DifferentiableAt ℂ (fun u => signedLegendreScale k (U u)) u :=
    (signed_legendre_scale_differentiable hsu.1 hsu.2).comp u hud.differentiableAt
  have hden := hSd.hasDerivAt.const_mul L
  have hdw := hdu.2.div hden (mul_ne_zero hL hs)
  refine ⟨hdu.1,hdw.congr_deriv ?_⟩
  let S := signedLegendreScale k (U u)
  by_cases hw : W u = 0
  · have hzero : Z u = 0 := (div_eq_zero_iff.mp hw).resolve_right (mul_ne_zero hL hs)
    have huv : U u = 0 := by rw [← hsq_u.self_of_nhds,hw,zero_pow two_ne_zero]
    have hv : V u = o := sub_eq_zero.mp ((div_eq_zero_iff.mp huv).resolve_right hδ)
    have hS : S = 1 := by simp [S,signedLegendreScale,huv,OSR.Toolkit.complex_sqrt_one]
    change (monicCubicSlope A B (V u)/(2*Y u)*(L*S)-Z u*_) / (L*S)^2 = L*S/(2*δ*Y u)
    simp only [hv,hzero,zero_mul,sub_zero,hS,mul_one,monic_cubic_legendre_slope hP]
    field_simp [hδ,hL,hru.2]
    linear_combination -hL₂
  · have hEq : (fun x => W x^2) =ᶠ[𝓝 u] U := hsq_u
    have hcomp := (hdw.fun_pow 2).congr_of_eventuallyEq hEq.symm
    have he := hcomp.unique hud
    change 2*(W u)^1*_ = _ at he
    -- Cancel the nonzero signed amplitude, not a vanishing derivative.
    simp only [pow_one] at he
    have hZ : Z u = W u*(L*S) := ((eq_div_iff (mul_ne_zero hL hs)).mp (show W u = Z u/(L*S) from rfl)).symm
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hw)
    rw [he,hZ]
    change W u*(L*S)/Y u/δ = 2*W u*(L*S/(2*δ*Y u))
    field_simp [hδ,hru.2]

private theorem cubic_inverse_rational {A B C b d o : ℂ} (hob : o ≠ b) :
    ∃ f g : ℂ → ℂ, RationalGerm o f ∧ RationalGerm o g ∧
      ∀ v z, z^2 = monicCubic A B C v → cubicSecantX A b (-d) v z = f v+z*g v := by
  let D : Polynomial ℂ := (X-Polynomial.C b)^2
  have hD : D.eval o ≠ 0 := by simpa [D] using pow_ne_zero 2 (sub_ne_zero.mpr hob)
  let N : Polynomial ℂ := X^3+Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C (C+d^2)
  let f (v : ℂ) := N.eval v / D.eval v-A-v-b
  let g (v : ℂ) := (2*d)/D.eval v
  have hf := ((RationalGerm.of_quotient N D hD).sub (RationalGerm.constant A)).sub
    (RationalGerm.ofPolynomial (x := o) (X : Polynomial ℂ)) |>.sub (RationalGerm.constant b)
  refine ⟨f,g,by simpa [f] using hf,by simpa [g] using RationalGerm.of_quotient (Polynomial.C (2*d)) D hD,?_⟩
  intro v z hz
  simp only [cubicSecantX, f,g,N,D,eval_pow,eval_X,eval_sub,eval_C,eval_mul,eval_add,div_pow]
  rw [show (z-(-d))^2 = z^2+z*(2*d)+d^2 by ring, hz]
  simp only [div_eq_mul_inv]
  ring

/-- A single secant re-centering followed by B2–B4 covers every nonbranch
point on the split complex cubic. The input rational coefficient must be
regular at the evaluation point. No principal-cut hypothesis on the
original chart or on any original pole is needed. The even component
uses the signed endpoint elliptic primitive; the odd component is rational. -/
theorem complex_recentered_split_cubic_near {r s h t : ℂ} {Y : ℂ → ℂ}
    (hrs : r ≠ s) (hrh : r ≠ h) (hsh : s ≠ h) (hy : Y t ≠ 0)
    (hSq : ∀ᶠ u in 𝓝 t, Y u^2 = (u-r)*(u-s)*(u-h))
    (hY : ∀ᶠ u in 𝓝 t, HasDerivAt Y (monicCubicSlope (-(r+s+h)) (r*s+r*h+s*h) u/(2*Y u)) u)
    {R : ℂ → ℂ} (hR : RationalGerm t R) :
    ∃ F : ℂ → ℂ, ∀ᶠ u in 𝓝 t, HasDerivAt F (R u/Y u) u := by
  let A := -(r+s+h)
  let B := r*s+r*h+s*h
  let C := -r*s*h
  have hSq' : ∀ᶠ u in 𝓝 t, Y u^2 = monicCubic A B C u := by
    filter_upwards [hSq] with u hu
    rw [hu]
    dsimp [A,B,C]
    ring
  obtain ⟨b,d,o,p,q,hop,hoq,hpq,hP,ht,hob,hb,hVo,hZo⟩ :=
    monic_cubic_center_exists hrs hrh hsh hSq.self_of_nhds hy
  let V (u : ℂ) := cubicSecantX A b d u (Y u)
  let Z (u : ℂ) := cubicSecantY A b d u (Y u)
  let δ := p-o
  let k := δ/(q-o)
  let L := ComplexFunctions.sqrt (δ^2*(q-o))
  let U (u : ℂ) := (V u-o)/δ
  let W (u : ℂ) := Z u/(L*signedLegendreScale k (U u))
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hop.symm
  have hk₀ : k ≠ 0 := div_ne_zero hδ (sub_ne_zero.mpr hoq.symm)
  have hk₁ : k ≠ 1 := by
    intro he
    have hh : p-o = q-o := (div_eq_one_iff_eq (sub_ne_zero.mpr hoq.symm)).mp he
    apply hpq
    linear_combination hh
  have hL₂ : L^2 = δ^2*(q-o) := OSR.SymbolicDerivative.FnC.sqrt_sq _
  have hL : L ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hL₂ ▸
    mul_ne_zero (pow_ne_zero 2 hδ) (sub_ne_zero.mpr hoq.symm))
  obtain ⟨hUeq,hcoords⟩ := complex_cubic_center_coordinates hop hoq hP ht hy hb hY hSq' hVo
  change (∀ᶠ u in 𝓝 t, W u^2 = U u) at hUeq
  change (∀ᶠ u in 𝓝 t, HasDerivAt V (Z u/Y u) u ∧
    HasDerivAt W (L*signedLegendreScale k (U u)/(2*δ*Y u)) u) at hcoords
  have hVlim : Tendsto V (𝓝 t) (𝓝 o) := by
    simpa only [show V t = o from hVo] using hcoords.self_of_nhds.1.continuousAt.tendsto
  have hWlim : Tendsto W (𝓝 t) (𝓝 0) := by
    have hW₀ : W t = 0 := by change Z t/_ = 0; rw [show Z t = 0 from hZo,zero_div]
    simpa only [hW₀] using hcoords.self_of_nhds.2.continuousAt.tendsto
  obtain ⟨f,g,hf,hg,hInv⟩ := cubic_inverse_rational (A := A) (B := B) (C := C) (d := d) hob
  have hPo : monicCubic A B C o = 0 := by
    rw [show monicCubic A B C o = (o-o)*(o-p)*(o-q) from hP o]
    simp
  have hfo : f o = t := by
    have he := hInv o 0 (by simp only [hPo,zero_pow two_ne_zero])
    have hinv := (monic_cubic_secant ht hb hSq'.self_of_nhds).2
    change V t ≠ b → cubicSecantX A b (-d) (V t) (Z t) = t ∧ _ at hinv
    rw [show V t = o from hVo,show Z t = 0 from hZo] at hinv
    simpa only [zero_mul,add_zero,(hinv hob).1] using he.symm
  obtain ⟨N,D,hD,hReq⟩ := hR
  have hQ : RationalGerm o (monicCubic A B C) := by
    exact (((RationalGerm.pow 3).add ((RationalGerm.pow 2).const_mul A)).add
      (by simpa only [pow_one] using (RationalGerm.pow (x := o) 1).const_mul B)).add (RationalGerm.constant C)
  obtain ⟨e,j,he,hj,hde⟩ := rational_descend_at_branch hQ hf hg hPo N D (by rwa [hfo])
  have hRde : ∀ᶠ u in 𝓝 t, R u = e (V u)+Z u*j (V u) := by
    have hre := continuousAt_id.eventually_ne ht
    filter_upwards [hSq',hVlim.eventually (continuousAt_id.eventually_ne hob),hre,hReq,hVlim.eventually hde]
      with u hSu hv hu hRu hdeu
    have hh := monic_cubic_secant hu hb hSu
    have heq : u = f (V u)+Z u*g (V u) := (hh.2 hv).1.symm.trans (hInv (V u) (Z u) hh.1)
    rw [hRu]
    conv_lhs => rw [heq]
    exact hdeu (Z u) hh.1
  obtain ⟨K,hK⟩ := hj.complex_integral_near
  obtain ⟨S,E,F₀,E₀,P,hE⟩ := complex_legendre_rational_near_zero hk₀ hk₁
    (rational_germ_affine (d := δ) he)
  let H := complexSignedLegendrePrimitive S id P k E F₀ E₀
  refine ⟨fun u => (2*δ/L)*H (W u)+K (V u),?_⟩
  have hscale : ∀ᶠ u in 𝓝 t, signedLegendreScale k (U u) ≠ 0 := by
    have hz : U t = 0 := by change (V t-o)/δ = 0; rw [show V t = o from hVo,sub_self,zero_div]
    have hc := (hcoords.self_of_nhds.1.continuousAt.sub_const o).div_const δ
    have hs : ContinuousAt (signedLegendreScale k) (U t) := by
      apply (signed_legendre_scale_differentiable ?_ ?_).continuousAt
      all_goals simp [hz,Complex.mem_slitPlane_iff]
    exact (hs.comp hc).eventually_ne (by simp [hz,signedLegendreScale,OSR.Toolkit.complex_sqrt_one])
  filter_upwards [hRde,hUeq,hcoords,hVlim.eventually hK,hWlim.eventually hE,hscale,
    hY.self_of_nhds.continuousAt.eventually_ne hy] with u hRu heq ⟨hVu,hWu⟩ hKu hEu hS hu
  have h₁ := (hEu.comp u hWu).const_mul (2*δ/L)
  have h₂ := hKu.comp u hVu
  refine (h₁.add h₂).congr_deriv ?_
  change (2*δ/L)*((e (o+δ*(W u)^2)/signedLegendreScale k ((W u)^2))*
      (L*signedLegendreScale k (U u)/(2*δ*Y u)))+j (V u)*(Z u/Y u) = _
  have hev : o+δ*U u = V u := by dsimp [U]; field_simp [hδ]; ring
  rw [heq,hev,hRu]
  generalize signedLegendreScale k (U u) = c at hS ⊢
  field_simp [hL,hδ,hu,hS]

private theorem complex_monic_cubic_sheet_deriv {A B C t : ℂ} {Y : ℂ → ℂ}
    (hy : Y t ≠ 0) (hc : ContinuousAt Y t)
    (hSq : ∀ᶠ u in 𝓝 t, Y u^2 = monicCubic A B C u) :
    ∀ᶠ u in 𝓝 t, HasDerivAt Y (monicCubicSlope A B u/(2*Y u)) u := by
  let c := monicCubic A B C t
  have hc₀ : c ≠ 0 := (show Y t^2 = c from hSq.self_of_nhds) ▸ pow_ne_zero 2 hy
  let v (u : ℂ) := monicCubic A B C u/c
  let Z (u : ℂ) := Y t*ComplexFunctions.sqrt (v u)
  have hv (u : ℂ) : HasStrictDerivAt v (monicCubicSlope A B u/c) u := by
    have h := hasStrictDerivAt_id u
    have he := ((((h.fun_pow 3).add ((h.fun_pow 2).const_mul A)).add (h.const_mul B)).add_const C).div_const c
    convert he using 1 <;> simp only [id_eq] <;> try ring
    funext w
    simp only [v,monicCubic,Pi.add_apply,div_eq_mul_inv]
    ring
  have hvt : v t = 1 := div_self hc₀
  have hsl₀ : v t ∈ Complex.slitPlane := by simp [hvt,Complex.mem_slitPlane_iff]
  have hsl : ∀ᶠ u in 𝓝 t, v u ∈ Complex.slitPlane :=
    (hv t).hasDerivAt.continuousAt (Complex.isOpen_slitPlane.mem_nhds hsl₀)
  have hZ₀ : Z t = Y t := by simp [Z,hvt,OSR.Toolkit.complex_sqrt_one]
  have hZd (u : ℂ) (hu : v u ∈ Complex.slitPlane) : DifferentiableAt ℂ Z u :=
    ((OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hv u) hu).const_mul (Y t)).hasDerivAt.differentiableAt
  have hsum : ∀ᶠ u in 𝓝 t, Y u+Z u ≠ 0 := (hc.add (hZd t hsl₀).continuousAt).eventually_ne
    (by change Y t+Z t ≠ 0; rw [hZ₀,← two_mul]; exact mul_ne_zero two_ne_zero hy)
  have hZsq (u : ℂ) : Z u^2 = monicCubic A B C u := by
    dsimp only [Z]
    rw [mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,show Y t^2 = c from hSq.self_of_nhds]
    dsimp [v]
    field_simp [hc₀]
  have hEq : Y =ᶠ[𝓝 t] Z := by
    filter_upwards [hSq,hsum] with u hs hu
    exact ((sq_eq_sq_iff_eq_or_eq_neg).mp (hs.trans (hZsq u).symm)).resolve_right
      (fun hh => hu (by rw [hh,neg_add_cancel]))
  filter_upwards [hsl,hc.eventually_ne hy,eventually_eventually_nhds.mpr hEq] with u hu hYu hEu
  have hEu' : Y =ᶠ[𝓝 u] Z := hEu
  have hZy : Z u ≠ 0 := hEu'.self_of_nhds ▸ hYu
  have hP : HasDerivAt (monicCubic A B C) (monicCubicSlope A B u) u := by
    have h := hasDerivAt_id u
    refine ((((h.fun_pow 3).add ((h.fun_pow 2).const_mul A)).add (h.const_mul B)).add_const C).congr_deriv ?_
    simp only [id_eq]
    ring
  have hdu := hasDerivAt_of_sheet_square (hZd u hu).hasDerivAt hP hZy (.of_forall hZsq)
  rw [← hEu'.self_of_nhds] at hdu
  exact hdu.congr_of_eventuallyEq hEu'

/-- Coverage lemma for an arbitrary leading coefficient on the original
cubic. No new evaluation-point restriction is added by normalization or
by re-centering. -/
theorem complex_split_cubic_recentered_near {r s h q t : ℂ} {Y R : ℂ → ℂ}
    (hrs : r ≠ s) (hrh : r ≠ h) (hsh : s ≠ h) (hq : q ≠ 0)
    (hy : Y t ≠ 0) (hc : ContinuousAt Y t)
    (hSq : ∀ᶠ u in 𝓝 t, Y u^2 = q*((u-r)*(u-s)*(u-h))) (hR : RationalGerm t R) :
    ∃ F : ℂ → ℂ, ∀ᶠ u in 𝓝 t, HasDerivAt F (R u/Y u) u := by
  let L := ComplexFunctions.sqrt q
  have hL₂ : L^2 = q := OSR.SymbolicDerivative.FnC.sqrt_sq _
  have hL : L ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hL₂ ▸ hq)
  let Z (u : ℂ) := Y u/L
  have hZ : Z t ≠ 0 := div_ne_zero hy hL
  have hZc : ContinuousAt Z t := hc.div_const L
  have hSs : ∀ᶠ u in 𝓝 t, Z u^2 = (u-r)*(u-s)*(u-h) := by
    filter_upwards [hSq] with u hu
    dsimp only [Z]
    rw [div_pow,hu,← hL₂,mul_div_cancel_left₀ _ (pow_ne_zero 2 hL)]
  have hSc : ∀ᶠ u in 𝓝 t, Z u^2 = monicCubic (-(r+s+h)) (r*s+r*h+s*h) (-r*s*h) u := by
    filter_upwards [hSs] with u hu
    rw [hu]
    ring
  obtain ⟨F,hF⟩ := complex_recentered_split_cubic_near hrs hrh hsh hZ hSs
    (complex_monic_cubic_sheet_deriv hZ hZc hSc) hR
  refine ⟨fun u => F u/L, ?_⟩
  filter_upwards [hF] with u hu
  refine (hu.div_const L).congr_deriv ?_
  change R u / (Y u/L) / L = _
  rw [div_div_eq_mul_div, mul_comm (R u) L, mul_div_assoc, mul_comm L, mul_div_cancel_right₀ _ hL]

end OSR.RubiExtension.Toolkit
