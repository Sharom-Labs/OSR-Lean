module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedQuadraticRadicalParts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Integration by parts for weighted inverse three-halves powers with a repeated root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RepeatedQuadraticRadical
open WeightedQuadraticRadical (add mul v i inv first second quad quad' discriminant source)

def boundary (affine : Bool) : Expr :=
  mul (mul (i (-1)) (mul (.pow first (v "m")) (.pow (second affine) (v "n"))))
    (inv (mul quad' (.app2 .root quad (i 2))))

def residual (affine : Bool) : Expr :=
  mul (mul (i (-1)) (boundary affine))
    (add (mul (mul (v "m") (v "e")) (inv first))
      (mul (mul (v "n") (WeightedQuadraticRadical.slope affine)) (inv (second affine))))

def result (affine : Bool) : Expr := add (boundary affine) (v "I1")

def rewrite (affine : Bool) : CalculusRule := { source affine with
  result := result affine
  integrals := [("I1", residual affine)]
  conditions := [.eq discriminant (.int 0), .ne (.var "c") (.int 0)] }

private theorem slope_squared {𝕜 : Type} [Field 𝕜] {a b c x : 𝕜}
    (hD : b^2 + -4*a*c = 0) : (b + 2*c*x)^2 = 4*c*(a+b*x+c*x^2) := by
  linear_combination hD

private theorem slope_ne_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c x : 𝕜}
    (hD : b^2 + -4*a*c = 0) (hc : c ≠ 0) (hq : a+b*x+c*x^2 ≠ 0) : b + 2*c*x ≠ 0 := by
  intro h
  have hs := slope_squared (x := x) hD
  rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hq hs.symm

private theorem weighted_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a b c x u v m n e g : 𝕜} (hD : b^2 + -4*a*c = 0) (hc : c ≠ 0)
    (hu : P.powDefined u m) (hv : P.powDefined v n)
    (hq : P.powDefined (a+b*x+c*x^2) (3*2⁻¹)) :
    let Q := a+b*x+c*x^2
    let R := I.root Q 2
    let K := b + 2*c*x
    let W := P.pow u m * P.pow v n;
    -1 * (m * P.pow u (m + -1) * e * P.pow v n + P.pow u m * (n * P.pow v (n + -1) * g)) * (K*R)⁻¹ +
      -1 * W * (-1 * ((K*R)^2)⁻¹ * (2*c*R + K*(2⁻¹*(R*Q⁻¹)*(b+c*(2*x))))) +
      -1 * (-1 * W * (K*R)⁻¹) * (m*e*u⁻¹ + n*g*v⁻¹) = W * (P.pow Q (3*2⁻¹))⁻¹ := by
  dsimp only
  have hu0 := L.pow.ne_zero _ _ hu
  have hv0 := L.pow.ne_zero _ _ hv
  have h1 := L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + -1) (-1) hu0 (by simp)
  have h2 := L.pow.pow_eq_pow_mul_zpow (p := n) (q := n + -1) (-1) hv0 (by simp)
  obtain ⟨hr, hq0, hqe⟩ := L.pow_three_halves hq
  have hR := L.root_ne_zero hr hq0
  have hk := slope_ne_zero hD hc hq0
  have hkk := slope_squared (x := x) hD
  rw [h1, h2, hqe, show b + c * (2*x) = b + 2*c*x by ring]
  generalize I.root (a+b*x+c*x^2) 2 = R at hR ⊢
  generalize (a+b*x+c*x^2) = Q at hq0 hkk ⊢
  generalize (b+2*c*x) = K at hk hkk ⊢
  generalize P.pow u m = U
  generalize P.pow v n = V
  simp only [zpow_neg_one, mul_inv_rev, mul_pow]
  field_simp
  linear_combination -U * V * u * v * hkk

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (affine : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite affine).conditions (rewrite affine).body
      (rewrite affine).result (rewrite affine).integrals := by
  cases affine
  · refine L.reduction_holds (derivative% (rewrite false)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
      result, residual, boundary, discriminant, first, second, WeightedQuadraticRadical.slope, quad, quad'] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual, boundary, discriminant,
      first, second, WeightedQuadraticRadical.slope, quad, quad', IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    obtain ⟨⟨hv, hu⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, -⟩ := L.pow_three_halves hq
    have hk := slope_ne_zero hc.1 hc.2 hq0
    have hR := L.root_ne_zero hr hq0
    have hb := And.intro (And.intro hu hv) (And.intro hr (mul_ne_zero hk hR))
    refine ⟨⟨hb, L.pow.ne_zero _ _ hu, L.pow.ne_zero _ _ hv⟩, ⟨hb, fun _ => hq0⟩, ?_⟩
    rw [mul_comm (P.pow x (env "n")) (P.pow (env "d" + env "e" * x) (env "m"))]
    simpa only [mul_one] using weighted_derivative L (e := env "e") (g := 1) hc.1 hc.2 hu hv hq
  · refine L.reduction_holds (derivative% (rewrite true)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_true, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
      result, residual, boundary, discriminant, first, second, WeightedQuadraticRadical.slope, quad, quad'] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual, boundary, discriminant,
      first, second, WeightedQuadraticRadical.slope, quad, quad', IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    obtain ⟨⟨hu, hv⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, -⟩ := L.pow_three_halves hq
    have hk := slope_ne_zero hc.1 hc.2 hq0
    have hR := L.root_ne_zero hr hq0
    have hb := And.intro (And.intro hu hv) (And.intro hr (mul_ne_zero hk hR))
    refine ⟨⟨hb, L.pow.ne_zero _ _ hu, L.pow.ne_zero _ _ hv⟩, ⟨hb, fun _ => hq0⟩, ?_⟩
    exact weighted_derivative L hc.1 hc.2 hu hv hq

end RepeatedQuadraticRadical

open RepeatedQuadraticRadical

open RepeatedQuadraticRadical

/-- Integrate the weighted inverse three-halves power by parts, without taking powers of the
coefficients of the linear factors. For a repeated root and nonzero leading coefficient,
`Q'` can vanish only where the input is already undefined. -/
def rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot : CalculusRule where
  id := "integration.rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:105"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.independent
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
  priority := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #105: integration by parts for arbitrary power exponents at a repeated root"
  provenance := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_real :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real true

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_complex :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Integrate the weighted inverse three-halves power by parts, without taking powers of the
coefficients of the linear factors. For a repeated root and nonzero leading coefficient,
`Q'` can vanish only where the input is already undefined. -/
def rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot : CalculusRule where
  id := "integration.rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:106"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.independent
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
  priority := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #106: integration by parts for arbitrary power exponents at a repeated root"
  provenance := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_real :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real false

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_complex :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rewrite, WeightedQuadraticRadical.source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
