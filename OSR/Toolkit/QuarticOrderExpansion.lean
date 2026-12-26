module

public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Tactic.TypeStar

/-! # Fourth-power partial fractions without an order restriction. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- The two quadratic denominators of the partial fraction decomposition. -/
theorem quartic_order_product {K : Type*} [CommRing K] {a b q r s y : K}
    (hq : q ^ 2 = 2) (hr : a = b * r ^ 4) :
    ((s*r)^2 - q*(s*r)*s*y + s^2*y^2) * ((s*r)^2 + q*(s*r)*s*y + s^2*y^2) * b =
      s^4 * (a+b*y^4) := by
  linear_combination -b * (s*r)^2 * (s*y)^2 * hq - s^4 * hr

/-- Integer quarters give coherent coordinates for all nonzero inputs, including negative orders. -/
theorem quartic_integer_coordinate {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P)
    {x n : K} (k : ℤ) (hx : x ≠ 0) (hk : n * 4⁻¹ = k) :
    (P.powDefined x (n * 4⁻¹) ∧ P.pow x (n * 4⁻¹) = x ^ k) ∧
    (P.powDefined x (n * 2⁻¹) ∧ P.pow x (n * 2⁻¹) = (x ^ k) ^ (2:ℕ)) ∧
    (P.powDefined x n ∧ P.pow x n = (x ^ k) ^ (4:ℕ)) := by
  exact ⟨L.pow_eq_of_zpow_eq (v := x) (e := n * 4⁻¹) k hx hk rfl,
    L.pow_eq_of_zpow_eq (v := x) (e := n * 2⁻¹) (r := (x ^ k) ^ (2:ℕ)) (k * 2) hx
      (by push_cast; linear_combination 2 * hk) (by rw [zpow_mul]; exact_mod_cast rfl),
    L.pow_eq_of_zpow_eq (v := x) (e := n) (r := (x ^ k) ^ (4:ℕ)) (k * 4) hx
      (by push_cast; linear_combination 4 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)⟩

/-- Conditions not related to the order of the binomial. -/
def quarticExpansionScales : List Condition :=
  [.ne (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.fn "s" (.args [.var "a", .var "b"])) (.int 0)]

/-- The quarter power must exist even at negative inputs when the source admits them. -/
def quarticIntegralCondition : Condition :=
  .int (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))

/-- A nonintegral exponent on `x` in the source already removes negative inputs. -/
def quarticFullDomainConditions (weighted : Bool) : List Condition :=
  (if weighted then .or quarticIntegralCondition (.or (.nint (.var "n")) (.nint (.var "m")))
    else .or quarticIntegralCondition (.nint (.var "n"))) :: quarticExpansionScales

/-- A quarter power and the compatible half, full, and shifted powers. -/
def QuarticCoordinate {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K}
    (P : PowerExtension I) (x n : K) : Prop :=
  P.powDefined x (n * 4⁻¹) ∧
  (P.powDefined x (n * 2⁻¹) ∧ P.pow x (n * 2⁻¹) = P.pow x (n * 4⁻¹) ^ (2:ℕ)) ∧
  P.pow x n = P.pow x (n * 4⁻¹) ^ (4:ℕ) ∧
  ∀ m, P.powDefined x m → P.powDefined x (m + -1 * n * 4⁻¹) ∧
    P.pow x (m + -1 * n * 4⁻¹) = P.pow x m * (P.pow x (n * 4⁻¹))⁻¹

theorem quartic_coordinate_of_integer {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P)
    {x n : K} (k : ℤ) (hx : x ≠ 0) (hk : n * 4⁻¹ = k) : QuarticCoordinate P x n := by
  obtain ⟨p1, p2, p4⟩ := quartic_integer_coordinate L k hx hk
  refine ⟨p1.1, ⟨p2.1, by rw [p1.2, p2.2]⟩, by rw [p1.2, p4.2], ?_⟩
  intro m hm
  rw [p1.2]
  exact L.shift 1 (-k) hm rfl (by push_cast; linear_combination -hk) (by rw [zpow_one,zpow_neg])

theorem quartic_coordinate_real (E : HeadInterpretation ℝ) {x n : ℝ} (hx : 0 < x) :
    QuarticCoordinate (PowerExtension.realWithHeads E) x n := by
  refine ⟨.inl hx, ⟨.inl hx, ?_⟩, ?_, fun m _ => ⟨.inl hx, ?_⟩⟩
  · change x ^ (n * 2⁻¹) = (x ^ (n * 4⁻¹)) ^ (2:ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  · change x ^ n = (x ^ (n * 4⁻¹)) ^ (4:ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  · change x ^ (m + -1 * n * 4⁻¹) = x ^ m * (x ^ (n * 4⁻¹))⁻¹
    rw [show m + -1 * n * 4⁻¹ = m - n * 4⁻¹ by ring, Real.rpow_sub hx, div_eq_mul_inv]

theorem quartic_coordinate_complex (E : HeadInterpretation ℂ) {x n : ℂ} (hx : x ∈ Complex.slitPlane) :
    QuarticCoordinate (PowerExtension.complexWithHeads E) x n := by
  have h0 := Complex.slitPlane_ne_zero hx
  refine ⟨.inl hx, ⟨.inl hx, ?_⟩, ?_, fun m _ => ⟨.inl hx, ?_⟩⟩
  · change x ^ (n * 2⁻¹) = (x ^ (n * 4⁻¹)) ^ (2:ℕ)
    rw [← Complex.cpow_mul_nat, show n * 2⁻¹ = n * 4⁻¹ * (↑(2:ℕ) : ℂ) by push_cast; ring]
  · change x ^ n = (x ^ (n * 4⁻¹)) ^ (4:ℕ)
    rw [← Complex.cpow_mul_nat]
    congr 1
    push_cast
    ring
  · change x ^ (m + -1 * n * 4⁻¹) = x ^ m * (x ^ (n * 4⁻¹))⁻¹
    rw [show m + -1 * n * 4⁻¹ = m - n * 4⁻¹ by ring, sub_eq_add_neg, Complex.cpow_add _ _ h0, Complex.cpow_neg]

/-- The numerical instances use the constant scale `s(a,b) = 1`. -/
def quarticExampleHeads (K : Type) [Zero K] [One K] : HeadInterpretation K :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- Set `a = b = x = 1`, `m = 0`, and choose the binomial exponent `n`. -/
def quarticExampleEnv {K : Type} [Zero K] [One K] (n : K) (key : String) : K :=
  if key = "n" then n else if key = "m" then 0 else 1

theorem quartic_example_scales {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P)
    (hs : I.ext.fn "s" [1,1] = 1) (hd : I.ext.fnDefined "s" [1,1]) (n : K) :
    AllConditionsHold I P (quarticExampleEnv n) quarticExpansionScales := by
  have hr := (L.root_of_pos 1 (by simpa using L.lt_nat 1 (by decide))).1
  simpa [quarticExpansionScales, quarticExampleEnv, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hs, hd] using
      (show I.rootDefined 1 2 ∧ I.root 1 2 ≠ 0 from ⟨hr, L.root_ne_zero hr one_ne_zero⟩)

end OSR.Toolkit
