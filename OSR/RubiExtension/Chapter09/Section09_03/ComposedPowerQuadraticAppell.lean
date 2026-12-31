module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerAppell
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadratic

@[expose] public section

/-! Two Appell moments for the signed conic child. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [RCLike K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K → K} {Off : K → Prop}

noncomputable def conicAppellChild (P : PowerExtension I) (F : K → K → K → K → K → K)
    (B C D r p : K) (m : ℤ) (y : K) : K :=
  let E := ((m : K)-1)/2
  let H := 2*r+B*y^2
  let V := C+D*r+D*B*y^2
  let z₁ := -(B/(2*r))*y^2
  let z₂ := -(D*B/(C+D*r))*y^2
  let J := P.pow H E * P.pow V p / (P.pow (1-z₁) E * P.pow (1-z₂) p)
  J * (r*squareAppellMoment F m E p y z₁ z₂ + B*squareAppellMoment F (m+2) E p y z₁ z₂)

private theorem conic_appell_child (L : InterpretationLaws I P) (A : AppellF1DerivativeLaws I P F Off)
    (defOff : ∀ z p, Off z → P.powDefined (1-z) p)
    {B C D r p y : K} {m : ℤ} (hr : r ≠ 0) (hV0 : C+D*r ≠ 0) (hm : Even m)
    (hy : 0 ≤ m ∨ y ≠ 0) :
    let E := ((m : K)-1)/2
    let k₁ := -(B/(2*r))
    let k₂ := -(D*B/(C+D*r))
    P.powDefined (2*r+B*y^2) E → P.powDefined (C+D*r+D*B*y^2) p →
    Off (k₁*y^2) → Off (k₂*y^2) →
    HasDerivAt (conicAppellChild P F B C D r p m) (conicWeight P B C D r p m y) y := by
  intro E k₁ k₂ hH hV h₁ h₂
  let w := fun t : K => t^2
  have hw : HasDerivAt w (2*y) y := by simpa [w] using hasDerivAt_pow 2 y
  have hn₁ := defOff (k₁*y^2) E h₁
  have hn₂ := defOff (k₂*y^2) p h₂
  have hR1 := affine_power_ratio L (a := 2*r) (b := B) (mul_ne_zero two_ne_zero hr) hw hH hn₁
  have hR2 := affine_power_ratio L (a := C+D*r) (b := D*B) hV0 hw hV hn₂
  have hR := hR1.fun_mul hR2
  rw [zero_mul, zero_add] at hR
  simp only [mul_zero] at hR
  have he : Even (m+2) := hm.add (by decide)
  have hy' : 0 ≤ m+2 ∨ y ≠ 0 := hy.elim (fun H => .inl (by omega)) Or.inr
  have hA := ((square_appell_moment A (p := E) (q := p) hm hy h₁ h₂).const_mul r).fun_add
    ((square_appell_moment A (p := E) (q := p) he hy' h₁ h₂).const_mul B)
  have h := hR.fun_mul hA
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have h1 := L.alg.ne_zero _ _ hn₁
    have h2 := L.alg.ne_zero _ _ hn₂
    have hh : y^(m+2) = y^m*y^2 := by
      rw [← zpow_ofNat (n := 2)]
      exact zpow_add' (hy.elim (fun h => .inr (by omega)) Or.inl)
    change 0 * _ + (P.pow (2*r+B*y^2) E / P.pow (1-k₁*y^2) E *
      (P.pow (C+D*r+D*B*y^2) p / P.pow (1-k₂*y^2) p)) * _ = _
    rw [zero_mul, zero_add, hh]
    change _ = y^m * (r+B*y^2) * P.pow (2*r+B*y^2) E * P.pow (C+D*r+D*B*y^2) p
    generalize P.pow (1-k₁*y^2) E = U at h1 ⊢
    generalize P.pow (1-k₂*y^2) p = V at h2 ⊢
    field_simp [h1, h2]
  · simp only [conicAppellChild, div_mul_div_comm, w, E, k₁, k₂]

/-- On the additional Appell argument charts the conic child is closed. -/
def SignedConicAppellStatement (P : PowerExtension I) (F : K → K → K → K → K → K)
    (Off : K → Prop) : Prop :=
  ∀ (A B C D r p t : K) (m : ℤ),
    B ≠ 0 → r^2 = A → r ≠ 0 → C+D*r ≠ 0 → Even m →
    I.rootDefined (A+B*t^2) 2 → A+B*t^2 ≠ 0 →
    let u := conicU I A B t
    let y := conicY I A B r t
    I.rootDefined (u+r) 2 → u+r ≠ 0 → P.powDefined (C+D*u) p →
    (0 ≤ m ∨ t ≠ 0) → Off (-(B/(2*r))*y^2) → Off (-(D*B/(C+D*r))*y^2) →
    HasDerivAt (fun x => 2 * conicAppellChild P F B C D r p m (conicY I A B r x))
      (t^m * P.pow (C+D*u) p) t

private theorem signed_conic_appell (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (A : AppellF1DerivativeLaws I P F Off) (defOff : ∀ z p, Off z → P.powDefined (1-z) p)
    (S : SignedConicStatement P) : SignedConicAppellStatement P F Off := by
  intro a b c d r p t m hB hr hr0 hv0 hm hq hq0 u y hh hh0 hp hx h₁ h₂
  obtain ⟨h0, hH, hu, hy, _⟩ := signed_coordinate L Q hr hq hq0 hh hh0
  change u = r+b*y^2 at hu
  have hy' : 0 ≤ m ∨ y ≠ 0 := hx.imp_right (fun ht h => ht (by simpa [y, h] using hy.symm))
  have hH' : 2*r+b*y^2 = u+r := by rw [hu]; ring
  have hv : c+d*r+d*b*y^2 = c+d*u := by rw [hu]; ring
  have hph : P.powDefined (2*r+b*y^2) (((m : K)-1)/2) := by
    rw [hH']
    have E : ((m : K)-1)/2 = (2 : K)⁻¹ * (((m-1 : ℤ) : K)) := by push_cast; ring
    rw [E]
    exact (L.alg.mul_int _ _ _ (L.root_pow _ _ hh hh0)).1
  have G := conic_appell_child L A defOff (B := b) (C := c) (D := d) (p := p)
    hr0 hv0 hm hy' hph (by rwa [hv]) h₁ h₂
  exact S a b c d r p t m _ hB hr hm hq hq0 hh hh0 hp hx G

theorem signed_conic_appell_holds_real :
    SignedConicAppellStatement PowerExtension.real realAppellF1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_real
  exact signed_conic_appell (P := PowerExtension.realWithHeads E) (.realWithHeads E) (.real E)
    (.real (by simp) hE) (fun _ _ h => .inl (sub_pos.mpr h)) signed_conic_holds_real

theorem signed_conic_appell_holds_complex :
    SignedConicAppellStatement PowerExtension.complex appellF1 (fun z => 1-z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_complex
  exact signed_conic_appell (P := PowerExtension.complexWithHeads E) (.complexWithHeads E) (.complex E)
    (.complex (by simp) hE) (fun _ _ h => .inl h) signed_conic_holds_complex

end OSR.RubiExtension.ComposedPowers
