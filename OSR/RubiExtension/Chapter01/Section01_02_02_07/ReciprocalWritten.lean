module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitTerminal
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

@[expose] public section

/-! # Written squarefree reciprocal pullback

The phase appears explicitly as the quotient of two sheets. Its square is
one on the whole open chart, so the quotient is locally constant. In
particular, this is not a principal-root product identity.
-/
namespace OSR.RubiExtension.QuarticQuotients.WrittenReciprocal

open OSR FractionalPower OSR.Toolkit Filter
open scoped Topology

noncomputable section

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

def inverseSquare (d e u : K) : K := (1-d*u)/(e*u)

def rationalWeight (a b c d e : K) (w : K → K) (m j k : ℤ) (u : K) : K :=
  let t := inverseSquare d e u
  (-(t^m * w t * (linear d e t)^j * (quadratic a b c t)^k)) / (2*e)

def chartPhase (I : FieldInterpretation K) (a b c d e x : K) : K :=
  I.root (cubic a b c d e (reciprocalCoordinate d e x)) 2 / reciprocalSheet I a b c d e x

/-- The literal residual and the polynomial-fraction construction use the same weight. -/
theorem rationalWeight_at_source {a b c d e x : K} (w : K → K) (m j k : ℤ)
    (he : e ≠ 0) (hd : linear d e (x^2) ≠ 0) :
    rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) =
      sourceMultiplier a b c d e w m j k x := by
  have h : inverseSquare d e (reciprocalCoordinate d e x) = x^2 := inverse_linear he hd
  simp only [rationalWeight,h,sourceMultiplier,weight]

private theorem chart_phase_eventually_constant (L : InterpretationLaws I P) {a b c d e x : K}
    (he : e ≠ 0) (hx : x ≠ 0) (hD : I.rootDefined (linear d e (x^2)) 2)
    (hT : I.rootDefined (quadratic a b c (x^2)) 2)
    (hD₀ : linear d e (x^2) ≠ 0) (hT₀ : quadratic a b c (x^2) ≠ 0)
    (hF : I.rootDefined (cubic a b c d e (reciprocalCoordinate d e x)) 2) :
    chartPhase I a b c d e =ᶠ[𝓝 x] fun _ => chartPhase I a b c d e x := by
  let D (v : K) := linear d e (v^2)
  let T (v : K) := quadratic a b c (v^2)
  let u (v : K) := reciprocalCoordinate d e v
  let F (v : K) := cubic a b c d e (u v)
  let Y (v : K) := reciprocalSheet I a b c d e v
  have hDd : DifferentiableAt K D x := by unfold D linear; fun_prop
  have hTd : DifferentiableAt K T x := by unfold T quadratic; fun_prop
  have hud : DifferentiableAt K u x := hDd.inv hD₀
  have hFd : DifferentiableAt K F x := by unfold F cubic; fun_prop
  have hd := L.hasDerivAt_root_comp hDd.hasDerivAt hD hD₀
  have ht := L.hasDerivAt_root_comp hTd.hasDerivAt hT hT₀
  have hy : Y x ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hD₀))
    (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hD₀)) (L.root_ne_zero hT hT₀))
  have hFy : F x = Y x ^ 2 := (square_reciprocal_sheet he hD₀ (L.root_sq _ hD) (L.root_sq _ hT)).symm
  have hf := L.hasDerivAt_root_comp hFd.hasDerivAt hF (hFy ▸ pow_ne_zero 2 hy)
  have hyc : ContinuousAt Y x := by
    unfold Y reciprocalSheet sheet
    exact (hud.continuousAt.pow 2).mul ((continuousAt_id.mul hd.1.continuousAt).mul ht.1.continuousAt)
  apply eventually_const_of_sq (K := 1) (hf.1.continuousAt.div hyc hy) one_ne_zero
  filter_upwards [hd.2,ht.2,hf.2,hDd.continuousAt.eventually_ne hD₀,hyc.eventually_ne hy] with v hd' ht' hf' hz hy'
  have hsq : Y v ^ 2 = F v := square_reciprocal_sheet he hz (L.root_sq _ hd') (L.root_sq _ ht')
  change (I.root (F v) 2 / Y v)^2 = 1
  rw [div_pow,L.root_sq _ hf',← hsq,div_self (pow_ne_zero 2 hy')]

/-- The residual is fed to the cubic reducer in `u`, with exact rational
weight and no further quartic match. A valid primitive of the residual
is pulled back on either real or principal-complex charts. -/
theorem pullback (L : InterpretationLaws I P) {a b c d e x : K} (w : K → K) (m j k : ℤ)
    (he : e ≠ 0) (hx : x ≠ 0)
    (hD : I.rootDefined (linear d e (x^2)) 2) (hT : I.rootDefined (quadratic a b c (x^2)) 2)
    (hDp : P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)))
    (hF : I.rootDefined (cubic a b c d e (reciprocalCoordinate d e x)) 2)
    (G : K → K)
    (hG : HasDerivAt G (rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) /
      I.root (cubic a b c d e (reciprocalCoordinate d e x)) 2) (reciprocalCoordinate d e x)) :
    HasDerivAt (fun v => chartPhase I a b c d e v * G (reciprocalCoordinate d e v))
      (poweredSource P a b c d e w m j k x) x := by
  let u := reciprocalCoordinate d e x
  let Y := reciprocalSheet I a b c d e x
  let G₀ := I.root (cubic a b c d e u) 2
  let C := chartPhase I a b c d e x
  have hd := L.pow.ne_zero _ _ hDp
  have ht := L.pow.ne_zero _ _ hTp
  have hy : Y ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hd))
    (mul_ne_zero (mul_ne_zero hx (L.root_ne_zero hD hd)) (L.root_ne_zero hT ht))
  have hY : Y^2 = cubic a b c d e u := square_reciprocal_sheet he hd (L.root_sq _ hD) (L.root_sq _ hT)
  have hG₀ : G₀ ≠ 0 := L.root_ne_zero hF (hY ▸ pow_ne_zero 2 hy)
  have hr := rationalWeight_at_source (a := a) (b := b) (c := c) w m j k he hd
  have hu : HasDerivAt (fun v => C*G v) (sourceMultiplier a b c d e w m j k x / Y) u := by
    refine (hG.const_mul C).congr_deriv ?_
    change C*(rationalWeight a b c d e w m j k u/G₀) = _
    rw [hr]
    change G₀/Y*(_/G₀) = _
    field_simp
  have h := from_reciprocal_terminal L w m j k he hx hD hT hDp hTp hu
  apply h.congr_of_eventuallyEq
  filter_upwards [chart_phase_eventually_constant L he hx hD hT hd ht hF] with v hv
  rw [hv]

/-- Coefficients absent from a literal pattern do not acquire a free binding. -/
def polynomialWeight (degree : ℕ) (A B C E t : K) : K :=
  A+B*t+(if degree < 2 then 0 else C*t^2)+(if degree < 3 then 0 else E*t^3)

def ReciprocalStatement (P : PowerExtension I) (Off : K → Prop) (pure monomial : Bool) (degree : ℕ) : Prop :=
  ∀ (A B C E a b c d e x : K) (M j k : ℤ),
    let b := if pure then 0 else b
    let m := if monomial then M else 0
    let w := polynomialWeight degree A B C E
    a*c*d*e ≠ 0 → b^2-4*a*c ≠ 0 → quadratic a b c (-d/e) ≠ 0 →
    P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)) →
    P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)) →
    x ≠ 0 → Off (cubic a b c d e (reciprocalCoordinate d e x)) →
    ∀ G : K → K,
      HasDerivAt G (rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) /
        I.root (cubic a b c d e (reciprocalCoordinate d e x)) 2) (reciprocalCoordinate d e x) →
      HasDerivAt (fun v => chartPhase I a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource P a b c d e w m j k x) x

private theorem reciprocal_chart (L : InterpretationLaws I P) {Off : K → Prop}
    (hOff : ∀ z, Off z → I.rootDefined z 2) (pure monomial : Bool) (degree : ℕ) :
    ReciprocalStatement P Off pure monomial degree := by
  intro A B C E a b c d e x M j k b' m w hab _ _ hDp hTp hx hF G hG
  have he : e ≠ 0 := fun hz => hab (by rw [hz,mul_zero])
  have hhalf (l : ℤ) : (2 : K)⁻¹ + ((l-1 : ℤ) : K) + 2⁻¹ = l := by
    push_cast
    field_simp
    ring
  exact pullback L w m j k he hx (L.root_of_half _ _ j hDp (hhalf j)) (L.root_of_half _ _ k hTp (hhalf k))
    hDp hTp (hOff _ hF) G hG

theorem reciprocal_holds_real (pure monomial : Bool) (degree : ℕ) :
    ReciprocalStatement PowerExtension.real (0 < ·) pure monomial degree :=
  reciprocal_chart InterpretationLaws.real (fun z hz => (InterpretationLaws.real.root_of_pos (u := z) hz).1) pure monomial degree

theorem reciprocal_holds_complex (pure monomial : Bool) (degree : ℕ) :
    ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) pure monomial degree :=
  reciprocal_chart InterpretationLaws.complex (fun z hz =>
    InterpretationLaws.complex.rootDefined_of_powDefined_half (show PowerExtension.complex.powDefined z 2⁻¹ from
      Or.inl hz)) pure monomial degree

theorem reciprocal_07_linear_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false false 1 :=
  reciprocal_holds_real false false 1

theorem reciprocal_07_linear_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 1 :=
  reciprocal_holds_complex false false 1

theorem reciprocal_07_quadratic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false false 2 :=
  reciprocal_holds_real false false 2

theorem reciprocal_07_quadratic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 2 :=
  reciprocal_holds_complex false false 2

theorem reciprocal_07_purelinear_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true false 1 :=
  reciprocal_holds_real true false 1

theorem reciprocal_07_purelinear_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 1 :=
  reciprocal_holds_complex true false 1

theorem reciprocal_07_purequadratic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true false 2 :=
  reciprocal_holds_real true false 2

theorem reciprocal_07_purequadratic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 2 :=
  reciprocal_holds_complex true false 2

theorem reciprocal_08_linear_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false true 1 :=
  reciprocal_holds_real false true 1

theorem reciprocal_08_linear_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 1 :=
  reciprocal_holds_complex false true 1

theorem reciprocal_08_quadratic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false true 2 :=
  reciprocal_holds_real false true 2

theorem reciprocal_08_quadratic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 2 :=
  reciprocal_holds_complex false true 2

theorem reciprocal_08_cubic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false true 3 :=
  reciprocal_holds_real false true 3

theorem reciprocal_08_cubic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false true 3 :=
  reciprocal_holds_complex false true 3

theorem reciprocal_08_purelinear_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true true 1 :=
  reciprocal_holds_real true true 1

theorem reciprocal_08_purelinear_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 1 :=
  reciprocal_holds_complex true true 1

theorem reciprocal_08_purequadratic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true true 2 :=
  reciprocal_holds_real true true 2

theorem reciprocal_08_purequadratic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 2 :=
  reciprocal_holds_complex true true 2

theorem reciprocal_08_purecubic_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true true 3 :=
  reciprocal_holds_real true true 3

theorem reciprocal_08_purecubic_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true true 3 :=
  reciprocal_holds_complex true true 3

theorem reciprocal_08_cubicunshifted_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) false false 3 :=
  reciprocal_holds_real false false 3

theorem reciprocal_08_cubicunshifted_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) false false 3 :=
  reciprocal_holds_complex false false 3

theorem reciprocal_08_purecubicunshifted_holds_real : ReciprocalStatement PowerExtension.real (0 < ·) true false 3 :=
  reciprocal_holds_real true false 3

theorem reciprocal_08_purecubicunshifted_holds_complex : ReciprocalStatement PowerExtension.complex (· ∈ Complex.slitPlane) true false 3 :=
  reciprocal_holds_complex true false 3

end
end OSR.RubiExtension.QuarticQuotients.WrittenReciprocal
