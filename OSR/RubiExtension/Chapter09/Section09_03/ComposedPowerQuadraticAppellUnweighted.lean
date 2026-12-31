module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadratic
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadraticUnweighted
public import OSR.Toolkit.AppellF1
import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadraticAppell

@[expose] public section

/-! Two Appell functions for the signed conic child without a power of the variable. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K → K} {Off : K → Prop}

noncomputable def conicAppellUnweighted (P : PowerExtension I) (F : K → K → K → K → K → K)
    (B C D r p y : K) : K :=
  let z₁ := -(B/(2*r))*y^2
  let z₂ := -(D*B/(C+D*r))*y^2
  P.pow (C+D*r+D*B*y^2) p * I.root (1-z₁) 2 / (I.root (2*r+B*y^2) 2 * P.pow (1-z₂) p) *
    (r*(y * F (1/2) (1/2) (-p) z₁ z₂) + B*(y^3/3 * F (3/2) (1/2) (-p) z₁ z₂))

/-- The closed form for `(c+d √(a+b x²))^p`, where both Appell arguments are off their cuts. -/
def SignedConicAppellUnweightedStatement (P : PowerExtension I) (F : K → K → K → K → K → K)
    (Off : K → Prop) : Prop :=
  ∀ (A B C D r p t : K),
    r^2 = A → r ≠ 0 → C+D*r ≠ 0 →
    I.rootDefined (A+B*t^2) 2 → A+B*t^2 ≠ 0 →
    let u := conicU I A B t
    let y := conicY I A B r t
    I.rootDefined (u+r) 2 → u+r ≠ 0 → P.powDefined (C+D*u) p →
    Off (-(B/(2*r))*y^2) → Off (-(D*B/(C+D*r))*y^2) →
    HasDerivAt (fun x => 2 * conicAppellUnweighted P F B C D r p (conicY I A B r x))
      (P.pow (C+D*u) p) t

/-- The exponent `-1/2` of the general rule at `m = 0` is the reciprocal of the root. -/
private theorem pow_neg_half (L : InterpretationLaws I P) {u : K} (h : P.powDefined u ((((0 : ℤ) : K)-1)/2)) :
    P.pow u ((((0 : ℤ) : K)-1)/2) = (I.root u 2)⁻¹ := by
  have e : (((0 : ℤ) : K)-1)/2 = -2⁻¹ := by push_cast; ring
  rw [e] at h ⊢
  have h0 := L.pow.ne_zero _ _ h
  have hd := L.pow_neg_defined h
  rw [neg_neg] at hd
  rw [L.pow_neg hd, L.pow_half _ h0]

private theorem conic_appell_unweighted (L : InterpretationLaws I P) (A : AppellF1DerivativeLaws I P F Off)
    (defOff : ∀ z p, Off z → P.powDefined (1-z) p) {B C D r p y : K} (hr : r ≠ 0) (hV0 : C+D*r ≠ 0)
    (hH : P.powDefined (2*r+B*y^2) ((((0 : ℤ) : K)-1)/2)) (hV : P.powDefined (C+D*r+D*B*y^2) p)
    (h₁ : Off (-(B/(2*r))*y^2)) (h₂ : Off (-(D*B/(C+D*r))*y^2)) :
    HasDerivAt (conicAppellUnweighted P F B C D r p) (conicUnweighted P B C D r p y) y := by
  have h := conic_appell_child L A defOff (B := B) (C := C) (D := D) (r := r) (p := p) (y := y) (m := 0)
    hr hV0 (by decide) (.inl le_rfl) hH hV h₁ h₂
  have near (g : K → K) (hg : Continuous g) (hd : P.powDefined (g y) ((((0 : ℤ) : K)-1)/2)) :
      ∀ᶠ v in 𝓝 y, P.powDefined (g v) ((((0 : ℤ) : K)-1)/2) :=
    hg.continuousAt.eventually (L.pow.defined_nhds _ _ hd)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [conicWeight, pow_neg_half L hH, conicUnweighted, zpow_zero]
    ring
  · filter_upwards [near (fun v => 2*r+B*v^2) (by fun_prop) hH, near (fun v => 1 - -(B/(2*r))*v^2) (by fun_prop) (defOff _ _ h₁)] with v a b
    have e1 : (((0 : ℤ) : K)+1)/2 = 1/2 := by push_cast; ring
    have e2 : (((0+2 : ℤ) : K)+1)/2 = 3/2 := by push_cast; ring
    have e4 : ((0 : ℤ) : K)+1 = 1 := by simp
    have e5 : ((0+2 : ℤ) : K)+1 = 3 := by push_cast; ring
    have e3 : -((((0 : ℤ) : K)-1)/2) = 1/2 := by push_cast; ring
    simp only [conicAppellUnweighted, conicAppellChild, squareAppellMoment, pow_neg_half L a, pow_neg_half L b,
      e1, e2, e3, e4, e5]
    rw [show ((0 : ℤ)+1) = 1 by rfl, show ((0 : ℤ)+2+1) = (3 : ℕ) by rfl, zpow_one, zpow_natCast]
    simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_one, mul_one]
    ring

private theorem signed_conic_appell_unweighted (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (A : AppellF1DerivativeLaws I P F Off) (defOff : ∀ z p, Off z → P.powDefined (1-z) p)
    (S : SignedConicUnweightedStatement P) : SignedConicAppellUnweightedStatement P F Off := by
  intro a b c d r p t hr hr0 hv0 hq hq0 u y hh hh0 hp h₁ h₂
  obtain ⟨-, hH, hu, -, -⟩ := signed_coordinate L Q hr hq hq0 hh hh0
  have hH' : 2*r+b*y^2 = u+r := hH.symm.trans (Q.sq _ hh)
  have hv : c+d*r+d*b*y^2 = c+d*u := by linear_combination -d*hu
  have hph : P.powDefined (2*r+b*y^2) ((((0 : ℤ) : K)-1)/2) := by
    rw [hH', show (((0 : ℤ) : K)-1)/2 = (2 : K)⁻¹ * (((-1 : ℤ) : K)) by push_cast; ring]
    exact (L.alg.mul_int _ _ _ (L.root_pow _ _ hh hh0)).1
  exact S a b c d r p t _ hr hq hq0 hh hh0 hp
    (conic_appell_unweighted L A defOff hr0 hv0 hph (by rwa [hv]) h₁ h₂)

theorem signed_conic_appell_unweighted_holds_real :
    SignedConicAppellUnweightedStatement PowerExtension.real realAppellF1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_real
  exact signed_conic_appell_unweighted (P := PowerExtension.realWithHeads E) (.realWithHeads E) (.real E)
    (.real (by simp) hE) (fun _ _ h => .inl (sub_pos.mpr h)) signed_conic_unweighted_holds_real

theorem signed_conic_appell_unweighted_holds_complex :
    SignedConicAppellUnweightedStatement PowerExtension.complex appellF1 (fun z => 1-z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_complex
  exact signed_conic_appell_unweighted (P := PowerExtension.complexWithHeads E) (.complexWithHeads E) (.complex E)
    (.complex (by simp) hE) (fun _ _ h => .inl h) signed_conic_unweighted_holds_complex

end OSR.RubiExtension.ComposedPowers
