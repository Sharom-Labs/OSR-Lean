module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.2.1.3, rule 107 with d = 0

RUBI's result contains (-d)^n in two places.  For d = 0 and an integer n > 0 it is 0, but a power with the
base 0 and a variable exponent has no value in the semantics of all exponents.  So this case is stated
without the two terms.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

/-- integration.rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction for d = 0; then the equation between the parameters gives a = 0. -/
def rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase : CalculusRule where
  id := "integration.rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.int 2)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["n", "d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.var "d") (.int 0),
    .eq (.var "a") (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))]
  priority := 201813
  description := "RUBI 1.2.1.3 #107, d = 0"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#107"

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.conditions rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.body
      rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.result rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.integrals := by
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, hq⟩ := hc
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq
  refine ⟨-e ^ (2 * k1 - k2 + 2), .of_forall fun x hF => ?_⟩
  simp only [mul_zero, zero_add] at hF ⊢
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hx := L.pow.ne_zero _ _ H1
  have hex := L.pow.ne_zero _ _ H2
  have he : e ≠ 0 := left_ne_zero_of_mul hex
  have hQ := L.pow.ne_zero _ _ H3
  have fac : b * x + c * x ^ 2 = x * (b + c * x) := by ring
  have hW : b + c * x ≠ 0 := right_ne_zero_of_mul (fac ▸ hQ)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H3 (by push_cast; ring)
  have shift : ∀ v : 𝕜, v ≠ 0 → v ^ (-k1 - 2) = (v ^ k1)⁻¹ * (v ^ 2)⁻¹ := fun v hv =>
    zpow_eq_of_exponent_shift (n := k1) hv (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 hx (by push_cast; ring) rfl
  have hp2 := L.pow_eq_of_zpow_eq (v := e * x) (e := (k1 : 𝕜)) (r := e ^ k1 * x ^ k1) k1 hex
    (by push_cast; ring) (mul_zpow _ _ _)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := b * x + c * x ^ 2) (e := ((-1) * 2 * (k1 : 𝕜) - 3) / 2)
    (r := I.root (b * x + c * x ^ 2) 2 * (((x ^ k1)⁻¹ * (x ^ 2)⁻¹) * (((b + c * x) ^ k1)⁻¹ * ((b + c * x) ^ 2)⁻¹)))
    (-k1 - 2) H3 (by push_cast; ring) (by
      rw [show (b * x + c * x ^ 2) ^ (-k1 - 2) = _ by rw [fac, mul_zpow, shift x hx, shift _ hW]])
  have hz4 : e ^ (2 * k1 - k2 + 2) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 2 :=
    zpow_eq_of_two_exponent_shift (m := k2) (n := k1) he (-1) 2 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 2)
    (r := (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 2) (2 * k1 - k2 + 2) he (by push_cast; ring) hz4
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 he (by push_cast; ring) rfl
  have hV : b * e + c * e * x = e * (b + c * x) := by ring
  have hp6 := L.pow_eq_of_zpow_eq (v := b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1 * 1)
    (r := ((e * (b + c * x)) ^ k1)⁻¹ * (e * (b + c * x))⁻¹) (-k1 - 1) (hV ▸ mul_ne_zero he hW)
    (by push_cast; ring) (by
      rw [hV]
      exact zpow_eq_of_exponent_shift (n := k1) (mul_ne_zero he hW) (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hz4, and_true]
  refine ⟨⟨⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩, hex⟩, hr1, L.root_ne_zero hr1 hQ⟩, hp4.1, by ring, ?_⟩
  have hs1 := L.root_sq _ hr1
  have hR := L.root_ne_zero hr1 hQ
  rw [mul_zpow]
  have h1 := zpow_ne_zero k1 he
  have h2 := zpow_ne_zero k2 he
  have h3 := zpow_ne_zero k1 hx
  have h4 := zpow_ne_zero k1 hW
  generalize I.root (b * x + c * x ^ 2) 2 = R at *
  generalize eW : b + c * x = W at *
  generalize e ^ k1 = X1 at *
  generalize e ^ k2 = X2 at *
  generalize x ^ k1 = X3 at *
  generalize W ^ k1 = X4 at *
  generalize x ^ k2 = X5 at *
  field_simp
  linear_combination (-X5) * hs1 - X5 * x * eW

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase_holds_real : rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase_holds_complex : rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReductionZeroConstantCase_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
