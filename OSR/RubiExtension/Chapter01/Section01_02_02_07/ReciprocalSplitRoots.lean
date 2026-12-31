module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalWritten
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

@[expose] public section

/-! # Written reciprocal pullback with two roots

The residual of `ReciprocalWritten.lean` has a linear factor and a quadratic under one root.
Here each of them has its own root, `Sqrt[e*(1-d*u)]*Sqrt[Q(u)]`, which is the form that the
released rules for `(d+e*x)^m*(f+g*x)^n*(a+b*x+c*x^2)^p` take, also with symbols for coefficients.
The two forms differ by a locally constant factor. Over the reals both radicands are positive
wherever the integrand is defined and `x ≠ 0`: at `u = 1/(d+e*x^2)` they are `(e*x*Sqrt[u])^2` and
`(e*u)^2*(a+b*x^2+c*x^4)`.
-/
namespace OSR.RubiExtension.QuarticQuotients.WrittenReciprocal

open OSR FractionalPower OSR.Toolkit Filter
open scoped Topology

noncomputable section

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

def linearRadicand (d e u : K) : K := e*(1-d*u)

def quadraticRadicand (a b c d e u : K) : K :=
  c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2

def splitSheet (I : FieldInterpretation K) (a b c d e u : K) : K :=
  I.root (linearRadicand d e u) 2 * I.root (quadraticRadicand a b c d e u) 2

def splitPhase (I : FieldInterpretation K) (a b c d e x : K) : K :=
  splitSheet I a b c d e (reciprocalCoordinate d e x) / (e^2 * reciprocalSheet I a b c d e x)

private theorem radicands_eq {a b c d e x : K} (hd : linear d e (x^2) ≠ 0) :
    linearRadicand d e (reciprocalCoordinate d e x) = (e*x)^2 * reciprocalCoordinate d e x ∧
    quadraticRadicand a b c d e (reciprocalCoordinate d e x) =
      (e*reciprocalCoordinate d e x)^2 * quadratic a b c (x^2) := by
  have h : 1 - d*reciprocalCoordinate d e x = e*reciprocalCoordinate d e x*x^2 := by
    unfold reciprocalCoordinate
    field_simp
    simp only [linear]
    ring
  refine ⟨by rw [linearRadicand,h]; ring, ?_⟩
  have h' : quadraticRadicand a b c d e (reciprocalCoordinate d e x) =
      a*e^2*reciprocalCoordinate d e x^2 + b*e*reciprocalCoordinate d e x*(1-d*reciprocalCoordinate d e x) +
        c*(1-d*reciprocalCoordinate d e x)^2 := by simp only [quadraticRadicand]; ring
  rw [h',h]
  simp only [quadratic]
  ring

private theorem split_phase_eventually_constant (L : InterpretationLaws I P) {a b c d e x : K}
    (he : e ≠ 0) (hx : x ≠ 0) (hD : I.rootDefined (linear d e (x^2)) 2)
    (hT : I.rootDefined (quadratic a b c (x^2)) 2)
    (hD₀ : linear d e (x^2) ≠ 0) (hT₀ : quadratic a b c (x^2) ≠ 0)
    (hV : I.rootDefined (linearRadicand d e (reciprocalCoordinate d e x)) 2)
    (hW : I.rootDefined (quadraticRadicand a b c d e (reciprocalCoordinate d e x)) 2) :
    splitPhase I a b c d e =ᶠ[𝓝 x] fun _ => splitPhase I a b c d e x := by
  let D (v : K) := linear d e (v^2)
  let T (v : K) := quadratic a b c (v^2)
  let u (v : K) := reciprocalCoordinate d e v
  let V (v : K) := linearRadicand d e (u v)
  let W (v : K) := quadraticRadicand a b c d e (u v)
  let Y (v : K) := reciprocalSheet I a b c d e v
  have hDd : DifferentiableAt K D x := by unfold D linear; fun_prop
  have hTd : DifferentiableAt K T x := by unfold T quadratic; fun_prop
  have hud : DifferentiableAt K u x := hDd.inv hD₀
  have hVd : DifferentiableAt K V x := by unfold V linearRadicand; fun_prop
  have hWd : DifferentiableAt K W x := by unfold W quadraticRadicand; fun_prop
  have hu₀ : u x ≠ 0 := inv_ne_zero hD₀
  have hV₀ : V x ≠ 0 := by
    change linearRadicand d e (u x) ≠ 0
    rw [(radicands_eq (a := a) (b := b) (c := c) hD₀).1]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero he hx)) hu₀
  have hW₀ : W x ≠ 0 := by
    change quadraticRadicand a b c d e (u x) ≠ 0
    rw [(radicands_eq hD₀).2]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero he hu₀)) hT₀
  have hd := L.hasDerivAt_root_comp hDd.hasDerivAt hD hD₀
  have ht := L.hasDerivAt_root_comp hTd.hasDerivAt hT hT₀
  have hv := L.hasDerivAt_root_comp hVd.hasDerivAt hV hV₀
  have hw := L.hasDerivAt_root_comp hWd.hasDerivAt hW hW₀
  have hy : Y x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu₀)
    (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hD₀)) (L.root_ne_zero hT hT₀))
  have hyc : ContinuousAt Y x := by
    unfold Y reciprocalSheet sheet
    exact (hud.continuousAt.pow 2).mul ((continuousAt_id.mul hd.1.continuousAt).mul ht.1.continuousAt)
  apply eventually_const_of_sq (K := 1)
    ((hv.1.continuousAt.mul hw.1.continuousAt).div (continuousAt_const.mul hyc)
      (mul_ne_zero (pow_ne_zero 2 he) hy)) one_ne_zero
  filter_upwards [hd.2,ht.2,hv.2,hw.2,hDd.continuousAt.eventually_ne hD₀,hyc.eventually_ne hy]
    with y hd' ht' hv' hw' hz hy'
  have hsq : Y y ^ 2 = cubic a b c d e (u y) :=
    square_reciprocal_sheet he hz (L.root_sq _ hd') (L.root_sq _ ht')
  change (I.root (V y) 2 * I.root (W y) 2 / (e^2 * Y y))^2 = 1
  rw [div_pow,mul_pow,mul_pow,L.root_sq _ hv',L.root_sq _ hw',div_eq_one_iff_eq
    (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 he)) (pow_ne_zero 2 hy')),hsq]
  simp only [V,W,linearRadicand,quadraticRadicand,cubic]
  field_simp
  ring

/-- A primitive of the residual with two roots pulls back to the source. -/
theorem split_pullback (L : InterpretationLaws I P) {a b c d e x : K} (w : K → K) (m j k : ℤ)
    (he : e ≠ 0) (hx : x ≠ 0)
    (hD : I.rootDefined (linear d e (x^2)) 2) (hT : I.rootDefined (quadratic a b c (x^2)) 2)
    (hDp : P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)))
    (hV : I.rootDefined (linearRadicand d e (reciprocalCoordinate d e x)) 2)
    (hW : I.rootDefined (quadraticRadicand a b c d e (reciprocalCoordinate d e x)) 2)
    (G : K → K)
    (hG : HasDerivAt G (e^2 * rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) /
      splitSheet I a b c d e (reciprocalCoordinate d e x)) (reciprocalCoordinate d e x)) :
    HasDerivAt (fun v => splitPhase I a b c d e v * G (reciprocalCoordinate d e v))
      (poweredSource P a b c d e w m j k x) x := by
  let u := reciprocalCoordinate d e x
  let Y := reciprocalSheet I a b c d e x
  let S := splitSheet I a b c d e u
  let C := splitPhase I a b c d e x
  have hd := L.pow.ne_zero _ _ hDp
  have ht := L.pow.ne_zero _ _ hTp
  have hu₀ : u ≠ 0 := inv_ne_zero hd
  have hy : Y ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu₀)
    (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hd)) (L.root_ne_zero hT ht))
  have hS : S ≠ 0 := by
    refine mul_ne_zero (L.root_ne_zero hV ?_) (L.root_ne_zero hW ?_)
    · rw [(radicands_eq (a := a) (b := b) (c := c) hd).1]
      exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero he hx)) hu₀
    · rw [(radicands_eq hd).2]
      exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero he hu₀)) ht
  have hr := rationalWeight_at_source (a := a) (b := b) (c := c) w m j k he hd
  have hu : HasDerivAt (fun v => C*G v) (sourceMultiplier a b c d e w m j k x / Y) u := by
    refine (hG.const_mul C).congr_deriv ?_
    change C*(e^2*rationalWeight a b c d e w m j k u/S) = _
    rw [hr]
    change S/(e^2*Y)*(e^2*_/S) = _
    field_simp
  have h := from_reciprocal_terminal L w m j k he hx hD hT hDp hTp hu
  apply h.congr_of_eventuallyEq
  filter_upwards [split_phase_eventually_constant L he hx hD hT hd ht hV hW] with v hv
  rw [hv]

def SplitReciprocalStatement (P : PowerExtension I) (Off : K → Prop) (pure monomial : Bool) (degree : ℕ) : Prop :=
  ∀ (A B C E a b c d e x : K) (M j k : ℤ),
    let b := if pure then 0 else b
    let m := if monomial then M else 0
    let w := polynomialWeight degree A B C E
    a*c*d*e ≠ 0 → b^2-4*a*c ≠ 0 → quadratic a b c (-d/e) ≠ 0 →
    P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)) →
    P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)) →
    x ≠ 0 → Off (linearRadicand d e (reciprocalCoordinate d e x)) →
    Off (quadraticRadicand a b c d e (reciprocalCoordinate d e x)) →
    ∀ G : K → K,
      HasDerivAt G (e^2 * rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) /
        splitSheet I a b c d e (reciprocalCoordinate d e x)) (reciprocalCoordinate d e x) →
      HasDerivAt (fun v => splitPhase I a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource P a b c d e w m j k x) x

private theorem split_reciprocal_chart (L : InterpretationLaws I P) {Off : K → Prop}
    (hOff : ∀ z, Off z → I.rootDefined z 2) (pure monomial : Bool) (degree : ℕ) :
    SplitReciprocalStatement P Off pure monomial degree := by
  intro A B C E a b c d e x M j k b' m w hab _ _ hDp hTp hx hV hW G hG
  have he : e ≠ 0 := fun hz => hab (by rw [hz,mul_zero])
  have hhalf (l : ℤ) : (2 : K)⁻¹ + ((l-1 : ℤ) : K) + 2⁻¹ = l := by
    push_cast
    field_simp
    ring
  exact split_pullback L w m j k he hx (L.root_of_half _ _ j hDp (hhalf j)) (L.root_of_half _ _ k hTp (hhalf k))
    hDp hTp (hOff _ hV) (hOff _ hW) G hG

theorem split_reciprocal_holds_real (pure monomial : Bool) (degree : ℕ) :
    SplitReciprocalStatement PowerExtension.real (0 < ·) pure monomial degree :=
  split_reciprocal_chart InterpretationLaws.real (fun z hz => (InterpretationLaws.real.root_of_pos (u := z) hz).1) pure monomial degree

theorem split_reciprocal_holds_complex (pure monomial : Bool) (degree : ℕ) :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) pure monomial degree :=
  split_reciprocal_chart InterpretationLaws.complex (fun z hz =>
    InterpretationLaws.complex.rootDefined_of_powDefined_half (show PowerExtension.complex.powDefined z 2⁻¹ from
      Or.inl hz)) pure monomial degree

theorem split_reciprocal_07_linear_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false false 1 := split_reciprocal_holds_real false false 1

theorem split_reciprocal_07_linear_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 1 := split_reciprocal_holds_complex false false 1

theorem split_reciprocal_07_quadratic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false false 2 := split_reciprocal_holds_real false false 2

theorem split_reciprocal_07_quadratic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 2 := split_reciprocal_holds_complex false false 2

theorem split_reciprocal_07_purelinear_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true false 1 := split_reciprocal_holds_real true false 1

theorem split_reciprocal_07_purelinear_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 1 := split_reciprocal_holds_complex true false 1

theorem split_reciprocal_07_purequadratic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true false 2 := split_reciprocal_holds_real true false 2

theorem split_reciprocal_07_purequadratic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 2 := split_reciprocal_holds_complex true false 2

theorem split_reciprocal_08_linear_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false true 1 := split_reciprocal_holds_real false true 1

theorem split_reciprocal_08_linear_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 1 := split_reciprocal_holds_complex false true 1

theorem split_reciprocal_08_quadratic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false true 2 := split_reciprocal_holds_real false true 2

theorem split_reciprocal_08_quadratic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 2 := split_reciprocal_holds_complex false true 2

theorem split_reciprocal_08_cubic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false true 3 := split_reciprocal_holds_real false true 3

theorem split_reciprocal_08_cubic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 3 := split_reciprocal_holds_complex false true 3

theorem split_reciprocal_08_purelinear_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true true 1 := split_reciprocal_holds_real true true 1

theorem split_reciprocal_08_purelinear_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 1 := split_reciprocal_holds_complex true true 1

theorem split_reciprocal_08_purequadratic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true true 2 := split_reciprocal_holds_real true true 2

theorem split_reciprocal_08_purequadratic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 2 := split_reciprocal_holds_complex true true 2

theorem split_reciprocal_08_purecubic_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true true 3 := split_reciprocal_holds_real true true 3

theorem split_reciprocal_08_purecubic_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 3 := split_reciprocal_holds_complex true true 3

theorem split_reciprocal_08_cubicunshifted_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) false false 3 := split_reciprocal_holds_real false false 3

theorem split_reciprocal_08_cubicunshifted_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 3 := split_reciprocal_holds_complex false false 3

theorem split_reciprocal_08_purecubicunshifted_holds_real :
    SplitReciprocalStatement PowerExtension.real (0 < ·) true false 3 := split_reciprocal_holds_real true false 3

theorem split_reciprocal_08_purecubicunshifted_holds_complex :
    SplitReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 3 := split_reciprocal_holds_complex true false 3

end
end OSR.RubiExtension.QuarticQuotients.WrittenReciprocal
