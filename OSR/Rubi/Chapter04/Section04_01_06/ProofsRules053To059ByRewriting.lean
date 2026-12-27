module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionRules

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real_integer_exponents : rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have g := guards _ (show rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.conditions[0]! ∈ rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting.conditions by simp [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting])
  normalise [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting,Defined,eval,FieldInterpretation.real, hn, RealFunctions.csc, RealFunctions.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.sin (env "d" + env "e" * w)
  let v := Real.cos (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting.conditions rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting.body rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting.result rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H4) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerHasValue P (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) n (P.pow (I.cos
      (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) n) := (Mo.mul (PowerHasValue.of H1) (PowerHasValue.of H4)).congr
      (by
      have hz0 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := hn2; have hz1 : I.cos
        (d + e * x) ≠ 0 := (L.fn.sec_ne _ H2); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n) (r := P.pow
      (I.cos (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) *
      (I.cos (d + e * x))⁻¹)) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (d + e * x)) (e := n + -1) (r := P.pow (I.cos (d + e * x)) n *
      (I.cos (d + e * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n + -1) (r := P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) n * (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n + -1) (r :=
      P.pow (I.cos (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) *
      (I.cos (d + e * x))⁻¹)) n * (b + a * I.cos (d + e * x) + c * I.sin (d + e * x))⁻¹) 1
      (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp1.1, ⟨⟨⟨H1, ⟨H2, H3⟩, H4⟩, hp1.1, mul_ne_zero ((L.pow_ne H1)) ((L.pow_ne H4))⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) n ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (I.cos (d + e * x)) n ≠ 0 := (L.pow_ne H1)
  have hx4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H4)
  have hn3 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) n = X4 at *
  generalize eD1 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D1 at *
  generalize eD2 : b + a * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real : rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .real := rubi04_01_06Rule054CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting.conditions rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting.body rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting.result rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H2)
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H4) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerHasValue P (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) n (P.pow (I.sin
      (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) n) := (Mo.mul (PowerHasValue.of H1) (PowerHasValue.of H4)).congr
      (by
      have hz0 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := hn2; have hz1 : I.sin
        (d + e * x) ≠ 0 := (L.fn.csc_ne _ H2); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n) (r := P.pow
      (I.sin (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) *
      (I.sin (d + e * x))⁻¹)) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (d + e * x)) (e := n + -1) (r := P.pow (I.sin (d + e * x)) n *
      (I.sin (d + e * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n + -1) (r := P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) n * (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n + -1) (r :=
      P.pow (I.sin (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) *
      (I.sin (d + e * x))⁻¹)) n * (b + a * I.sin (d + e * x) + c * I.cos (d + e * x))⁻¹) 1
      (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp1.1, ⟨⟨⟨H1, ⟨H2, H3⟩, H4⟩, hp1.1, mul_ne_zero ((L.pow_ne H1)) ((L.pow_ne H4))⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H2 rfl, fun _ => FunctionHasDerivativeAt.cot L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) n ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (I.sin (d + e * x)) n ≠ 0 := (L.pow_ne H1)
  have hx4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H4)
  have hn3 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) n = X4 at *
  generalize eD1 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D1 at *
  generalize eD2 : b + a * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real : rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .real := rubi04_01_06Rule055SinPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting.conditions rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting.body rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting.result rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain rfl : m = -n := by linear_combination hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n) (r := (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H5) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerHasValue P (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) n ((P.pow (I.cos
      (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (-n))⁻¹) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hp1).congr
      (by
      have hz0 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := hn2; have hz1 : I.cos
        (d + e * x) ≠ 0 := (L.fn.sec_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n) (r :=
      (P.pow (I.cos (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := (I.cos (d + e * x))⁻¹) (e := n + -1) (r := P.pow (I.cos
      (d + e * x))⁻¹ n * (I.cos (d + e * x))⁻¹⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n + -1) (r :=
      (P.pow (I.cos (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹ * (b + a * I.cos (d + e * x) + c * I.sin
      (d + e * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n + -1) (r := (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹ * (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (inv_ne_zero ((L.pow_ne H5)))⟩, ⟨⟨⟨⟨H3,
      H2⟩, hp2.1⟩, ⟨⟨H3, H4⟩, hp1.1⟩, inv_ne_zero ((L.pow_ne H5))⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (I.cos (d + e * x))⁻¹ n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn3 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hx4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H5)
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize P.pow X1⁻¹ n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) (-n) = X4 at *
  generalize eD1 : b + a * X1 + c * X2 = D1 at *
  generalize eD2 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real : rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .real := rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting.conditions rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting.body rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting.result rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain rfl : m = -n := by linear_combination hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n) (r := (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H5) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerHasValue P (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) n ((P.pow (I.sin
      (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (-n))⁻¹) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hp1).congr
      (by
      have hz0 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := hn2; have hz1 : I.sin
        (d + e * x) ≠ 0 := (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n) (r :=
      (P.pow (I.sin (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := (I.sin (d + e * x))⁻¹) (e := n + -1) (r := P.pow (I.sin
      (d + e * x))⁻¹ n * (I.sin (d + e * x))⁻¹⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n + -1) (r :=
      (P.pow (I.sin (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹ * (b + a * I.sin (d + e * x) + c * I.cos
      (d + e * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n + -1) (r := (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹ * (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (inv_ne_zero ((L.pow_ne H5)))⟩, ⟨⟨⟨⟨H3,
      H2⟩, hp2.1⟩, ⟨⟨H3, H4⟩, hp1.1⟩, inv_ne_zero ((L.pow_ne H5))⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl,
      fun _ => FunctionHasDerivativeAt.cot L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (I.sin (d + e * x))⁻¹ n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn3 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hx4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H5)
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize P.pow X1⁻¹ n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) (-n) = X4 at *
  generalize eD1 : b + a * X1 + c * X2 = D1 at *
  generalize eD2 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real : rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .real := rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.conditions rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.body rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.result rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H6)
  have hz1 : I.cos (d + e * x) ^ (-k1) = (I.cos (d + e * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.sec_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := (I.cos (d + e * x))⁻¹) (e := (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show (I.cos (d + e * x))⁻¹ = I.cos (d + e * x) ^ (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.cos
            (d + e * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H10) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ (-k1) = ((a * I.cos
      (d + e * x) + b + c * I.sin (d + e * x)) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := -(k1 : 𝕜)) (r := ((a * I.cos (d + e * x) + b + c * I.sin
      (d + e * x)) ^ k1)⁻¹ * I.cos (d + e * x) ^ k1) (-k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
          (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * I.cos (d + e * x) ^ (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (-k1) = k1 by ring, hz2])
  have hn2 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := (k1 : 𝕜))
      (r := (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ k1) k1 (hn2)
      (by push_cast; ring) (by
      rw [show b + a * I.cos (d + e * x) + c * I.sin (d + e * x) = (a * I.cos
          (d + e * x) + b + c * I.sin (d + e * x)) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  have hx2 : (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : I.cos (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H6))
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (a * X1 + b + c * X2) ^ k1 = X4 at *
  field_simp <;> ring

theorem rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real : rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .real := rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_complex : rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.conditions rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.body rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.result rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H6)
  have hz1 : I.sin (d + e * x) ^ (-k1) = (I.sin (d + e * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.csc_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := (I.sin (d + e * x))⁻¹) (e := (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show (I.sin (d + e * x))⁻¹ = I.sin (d + e * x) ^ (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.sin
            (d + e * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H10) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ (-k1) = ((a * I.sin
      (d + e * x) + b + c * I.cos (d + e * x)) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := -(k1 : 𝕜)) (r := ((a * I.sin (d + e * x) + b + c * I.cos
      (d + e * x)) ^ k1)⁻¹ * I.sin (d + e * x) ^ k1) (-k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
          (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * I.sin (d + e * x) ^ (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (-k1) = k1 by ring, hz2])
  have hn2 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := (k1 : 𝕜))
      (r := (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ k1) k1 (hn2)
      (by push_cast; ring) (by
      rw [show b + a * I.sin (d + e * x) + c * I.cos (d + e * x) = (a * I.sin
          (d + e * x) + b + c * I.cos (d + e * x)) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  have hx2 : (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : I.sin (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H6))
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (a * X1 + b + c * X2) ^ k1 = X4 at *
  field_simp <;> ring

theorem rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real : rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .real := rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_complex : rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
