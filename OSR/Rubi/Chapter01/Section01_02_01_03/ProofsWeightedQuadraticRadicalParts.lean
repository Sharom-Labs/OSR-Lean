module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Integration by parts for weighted inverse three-halves powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace WeightedQuadraticRadical

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
def first := add (v "d") (mul (v "e") (v "x"))
def second (withIntercept : Bool) := if withIntercept then add (v "f") (mul (v "g") (v "x")) else v "x"
def slope (withIntercept : Bool) := if withIntercept then v "g" else i 1
def quad := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))
def quad' := add (v "b") (mul (mul (i 2) (v "c")) (v "x"))

def discriminant : Expr := add (.pow (v "b") (i 2)) (mul (mul (i (-4)) (v "a")) (v "c"))

def boundary (affine : Bool) : Expr :=
  mul (mul (i (-2)) (inv discriminant))
    (mul (mul (.pow first (v "m")) (.pow (second affine) (v "n")))
      (mul quad' (inv (.app2 .root quad (i 2)))))

def residual (affine : Bool) : Expr :=
  mul (mul (i (-1)) (boundary affine))
    (add (mul (mul (v "m") (v "e")) (inv first))
      (mul (mul (v "n") (slope affine)) (inv (second affine))))

def result (affine : Bool) : Expr := add (boundary affine) (v "I1")

def source (affine : Bool) : CalculusRule :=
  if affine then rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction
  else rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction

def rewrite (affine : Bool) : CalculusRule := { source affine with
  result := result affine
  integrals := [("I1", residual affine)]
  conditions := [.ne discriminant (.int 0)] }

private theorem raw_derivative_identity {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {a b c x : 𝕜} (hD : b^2 + -4*a*c ≠ 0) (hQ : a+b*x+c*x^2 ≠ 0) :
    -2 * (b^2 + -4*a*c)⁻¹ * (2*c - (b+2*c*x)^2 * (2*(a+b*x+c*x^2))⁻¹) =
      (a+b*x+c*x^2)⁻¹ := by
  have hh : (2*c - (b+2*c*x)^2 * (2*(a+b*x+c*x^2))⁻¹) =
      -(b^2 + -4*a*c) * (2*(a+b*x+c*x^2))⁻¹ := by
    field_simp
    ring
  rw [hh]
  field_simp [show b^2 + -(4*a*c) ≠ 0 by convert hD using 1; ring]

private theorem weighted_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a b c x u v m n e g : 𝕜} (hD : b ^ 2 + -4*a*c ≠ 0)
    (hu : P.powDefined u m) (hv : P.powDefined v n)
    (hq : P.powDefined (a+b*x+c*x^2) (3*2⁻¹)) :
    let R := I.root (a+b*x+c*x^2) 2
    let J := (b^2 + -4*a*c)⁻¹
    let W := P.pow u m * P.pow v n
    let K := b + 2*c*x;
    -2 * J * ((m * P.pow u (m + -1) * e * P.pow v n + P.pow u m * (n * P.pow v (n + -1) * g)) * (K * R⁻¹) +
      W * (2*c*R⁻¹ + K * (-1*(R^2)⁻¹*(2⁻¹*(R*(a+b*x+c*x^2)⁻¹)*(b+c*(2*x)))))) +
    -1 * (-2 * J * (W * (K * R⁻¹))) * (m*e*u⁻¹ + n*g*v⁻¹) =
    W * (P.pow (a+b*x+c*x^2) (3*2⁻¹))⁻¹ := by
  dsimp only
  have h1 := L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + -1) (-1) (L.pow.ne_zero _ _ hu) (by simp)
  have h2 := L.pow.pow_eq_pow_mul_zpow (p := n) (q := n + -1) (-1) (L.pow.ne_zero _ _ hv) (by simp)
  obtain ⟨hr, hq0, hqeq⟩ := L.pow_three_halves hq
  have hR := L.root_ne_zero hr hq0
  rw [h1, h2, hqeq]
  simp only [zpow_neg_one, mul_inv_rev]
  have hid := raw_derivative_identity hD hq0
  calc
    _ = (P.pow u m * P.pow v n) * (I.root (a+b*x+c*x^2) 2)⁻¹ *
        (-2 * (b^2 + -4*a*c)⁻¹ * (2*c - (b+2*c*x)^2 * (2*(a+b*x+c*x^2))⁻¹)) := by
      rw [mul_inv_rev]
      generalize I.root (a+b*x+c*x^2) 2 = R at hR ⊢
      generalize (a+b*x+c*x^2) = Q at *
      generalize (b^2 + -4*a*c) = D at *
      generalize P.pow u m = U
      generalize P.pow v n = V
      field_simp [hR, hD, hq0, L.pow.ne_zero _ _ hu, L.pow.ne_zero _ _ hv]
      ring
    _ = _ := by rw [hid]; ring

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (affine : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite affine).conditions (rewrite affine).body
      (rewrite affine).result (rewrite affine).integrals := by
  cases affine
  · refine L.reduction_holds (derivative% (rewrite false)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_false, Bool.false_eq_true,
      rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction,
      result, residual, boundary, discriminant, first, second, slope, quad, quad'] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual, boundary, discriminant,
      first, second, slope, quad, quad', IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    obtain ⟨⟨hv, hu⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, -⟩ := L.pow_three_halves hq
    have hb := And.intro hc (And.intro (And.intro hu hv) (And.intro hr (L.root_ne_zero hr hq0)))
    refine ⟨⟨hb, L.pow.ne_zero _ _ hu, L.pow.ne_zero _ _ hv⟩, ⟨hb, fun _ => hq0⟩, ?_⟩
    rw [mul_comm (P.pow x (env "n")) (P.pow (env "d" + env "e" * x) (env "m"))]
    simpa only [mul_one] using weighted_derivative L (e := env "e") (g := 1) hc hu hv hq
  · refine L.reduction_holds (derivative% (rewrite true)) rfl (by decide) fun env hc x hF => ?_
    simp only [rewrite, source, ite_true, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction,
      result, residual, boundary, discriminant, first, second, slope, quad, quad'] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false,
      Function.update_of_ne, Function.update_self, residual, boundary, discriminant,
      first, second, slope, quad, quad', IsDifferentiableTerm, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, not_false_eq_true,
      true_and, and_true, zpow_neg_one] at ⊢
    read_rule
    obtain ⟨⟨hu, hv⟩, hq, -⟩ := hF
    replace hq := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
    obtain ⟨hr, hq0, -⟩ := L.pow_three_halves hq
    have hb := And.intro hc (And.intro (And.intro hu hv) (And.intro hr (L.root_ne_zero hr hq0)))
    exact ⟨⟨hb, L.pow.ne_zero _ _ hu, L.pow.ne_zero _ _ hv⟩, ⟨hb, fun _ => hq0⟩,
      weighted_derivative L hc hu hv hq⟩

end WeightedQuadraticRadical

open WeightedQuadraticRadical

/-- Integrate the weighted inverse three-halves power by parts, without taking powers of the
coefficients of the linear factors. The discriminant is the only parameter denominator. -/
def rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts : CalculusRule where
  id := "integration.rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:105"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.independent
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #105: integration by parts for arbitrary power exponents"
  provenance := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts_holds_real :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real true

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts_holds_complex :
    rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts, rewrite, source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, discriminant,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts.body := by
  norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts, rewrite, source, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, discriminant,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Integrate the weighted inverse three-halves power by parts, without taking powers of the
coefficients of the linear factors. The discriminant is the only parameter denominator. -/
def rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts : CalculusRule where
  id := "integration.rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:106"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.independent
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.priority
  description := "RUBI 1.2.1.3 #106: integration by parts for arbitrary power exponents"
  provenance := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.provenance

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts_holds_real :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real false

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts_holds_complex :
    rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts, rewrite, source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, discriminant,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1 / 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts.body := by
  norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts, rewrite, source, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, discriminant,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
