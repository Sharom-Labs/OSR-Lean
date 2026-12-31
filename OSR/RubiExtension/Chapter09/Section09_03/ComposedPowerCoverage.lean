module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerLinear
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerPositive
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadraticAppell
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadraticAppellUnweighted
public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerReciprocalSquare
import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerPole

@[expose] public section

/-! Local coverage on the charts of §9.3, with no assertion across an excluded point. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [RCLike K] {I : FieldInterpretation K}

/-- A pole chart both admits its argument and differentiates the written primitive. -/
def PoleLettersCover (P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (h p t : K) (l : ℕ), 0 < l → h ≠ 0 → (∀ j : ℤ, p ≠ j) →
    P.powDefined t p → t ≠ h →
    (Off (t/h) ∧ HasDerivAt (fun x => (-h)^(-(l : ℤ)) *
      (P.pow x (p+1)/(p+1) * F (l : K) (p+1) (p+1+1) (x/h))) (P.pow t p/(t-h)^l) t) ∨
    (Off (h/t) ∧ HasDerivAt (fun x => -(P.pow x⁻¹ ((l : K)-p-1)/((l : K)-p-1) *
      F (l : K) ((l : K)-p-1) ((l : K)-p-1+1) (h/x))) (P.pow t p/(t-h)^l) t)

private theorem pole_letters_cover {P : PowerExtension I} {F : K → K → K → K → K} {Off : K → Prop}
    (D : DirectPoleStatement P F Off) (R : ReciprocalPoleStatement P F Off)
    (U : ∀ {h t}, h ≠ 0 → t ≠ h → Off (t/h) ∨ Off (h/t)) : PoleLettersCover P F Off := by
  intro h p t l hl hh hp hd ht
  exact (U hh ht).imp (fun ho => ⟨ho, D h p t l hl hh hp hd ht ho⟩)
    (fun ho => ⟨ho, R h p t l hl hh hp hd ht ho⟩)

/-- The transfers hold whenever the displayed residual has a primitive there;
    the terminal fields provide primitives on the indicated pointwise charts. -/
structure ComposedPowerLocalCoverage (P : PowerExtension I) (Gauss : K → K → K → K → K)
    (Appell : K → K → K → K → K → K) (Off : K → Prop) : Prop where
  pole : PoleLettersCover P Gauss Off
  aligned : LatticeStatement P
  alignedAtOrigin : PolynomialLatticeStatement P
  innerPower : InnerPowerStatement P
  positiveOrder : PositiveLatticeStatement P Gauss Off
  signedConic : SignedConicStatement P
  conicAppell : SignedConicAppellStatement P Appell Off
  signedConicUnweighted : SignedConicUnweightedStatement P
  conicAppellUnweighted : SignedConicAppellUnweightedStatement P Appell Off
  reciprocalSquare : ReciprocalSquareStatement P
  splitReciprocalSquare : ReciprocalSquareSplitStatement P
  linearReciprocal : LinearReciprocalStatement P Appell Off

theorem composed_power_local_coverage_real :
    ComposedPowerLocalCoverage PowerExtension.real realHypergeometric2F1 realAppellF1 (· < 1) :=
  ⟨pole_letters_cover direct_pole_holds_real reciprocal_pole_holds_real pole_chart_coverage_real,
    lattice_holds_real, polynomial_lattice_holds_real, inner_power_holds_real, positive_lattice_holds_real,
    signed_conic_holds_real, signed_conic_appell_holds_real, signed_conic_unweighted_holds_real,
    signed_conic_appell_unweighted_holds_real, reciprocal_square_holds_real,
    reciprocal_square_split_holds_real, linear_reciprocal_holds_real⟩

theorem composed_power_local_coverage_complex :
    ComposedPowerLocalCoverage PowerExtension.complex hypergeometric2F1 appellF1
      (fun z => 1-z ∈ Complex.slitPlane) :=
  ⟨pole_letters_cover direct_pole_holds_complex reciprocal_pole_holds_complex pole_chart_coverage_complex,
    lattice_holds_complex, polynomial_lattice_holds_complex, inner_power_holds_complex, positive_lattice_holds_complex,
    signed_conic_holds_complex, signed_conic_appell_holds_complex, signed_conic_unweighted_holds_complex,
    signed_conic_appell_unweighted_holds_complex, reciprocal_square_holds_complex,
    reciprocal_square_split_holds_complex, linear_reciprocal_holds_complex⟩

end OSR.RubiExtension.ComposedPowers
