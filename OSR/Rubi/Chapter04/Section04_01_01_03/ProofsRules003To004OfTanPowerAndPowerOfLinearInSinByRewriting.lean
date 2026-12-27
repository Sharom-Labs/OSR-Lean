module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section04_01_01_03.conditionANonzeroOrMZero : Condition := .or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))

def rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate : CalculusRule :=
  { rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting with
    id := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.var "p") (.app2 .mul (.int 2) (.var "m"))] ++ [Section04_01_01_03.conditionANonzeroOrMZero] }

theorem Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity {K : Type} [Field K] (a b S C : K) (k : ℤ)
    (h : a^2-b^2=0) (circle : S^2+C^2=1) (ha : a ≠ 0) (hc : C ≠ 0) :
    a + -(b*S) ≠ 0 ∧
     (S/C)^(2*k) * (a+b*S)^k = a^(2*k) * (S^(2*k) * ((a+ -(b*S))^k)⁻¹) := by
  have prod : (a+b*S)*(a+ -(b*S)) = a^2*C^2 := by grobner
  have nz : a+ -(b*S) ≠ 0 := by intro hz; rw [hz,mul_zero] at prod; exact (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc)) prod.symm
  refine ⟨nz,?_⟩
  have base : (S/C)^2*(a+b*S) = a^2*(S^2*(a+ -(b*S))⁻¹) := by
    generalize hq : a + -(b*S) = Q at nz prod ⊢
    field_simp [hc,nz]
    grobner
  have eq := congrArg (fun y : K => y^k) base
  simpa only [zpow_mul, zpow_ofNat, mul_zpow, inv_zpow] using eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.Holds .complex := by
  apply SymbolicDerivative.scaled_rewriting_holds_with_definedness rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.body (rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[0]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have g1 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[1]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have gp := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[3]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have ga := guards Section04_01_01_03.conditionANonzeroOrMZero (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate])
  normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq_some_iff _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq_some_iff _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

theorem rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.Holds .real := by
  apply SymbolicDerivative.scaled_rewriting_holds_with_definedness rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.body (rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[0]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have g1 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[1]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have gp := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[3]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have ga := guards Section04_01_01_03.conditionANonzeroOrMZero (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate])
  normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq_some_iff _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq_some_iff _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip,hk,Real.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip,hk,Real.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting_holds_complex_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting, rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate, Section04_01_01_03.conditionANonzeroOrMZero]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting, rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate, Section04_01_01_03.conditionANonzeroOrMZero]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * (1 / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (e + f * x) ^ (2 * k2) = (I.sin (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k2) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-(2 * k2)) = ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k2) (L.fn.tan_ne _ H6) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := 2 * (k2 : 𝕜)) (r :=
      (I.sin (e + f * x) ^ k2) ^ 2 * ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹) (2 * k2)
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (e + f * x)),
            show (-1 : ℤ) * (2 * k2) = -(2 * k2) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hz3 : a ^ (2 * k2) = (a ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k2 : 𝕜)) (r := (a ^ k2) ^ 2) (2 * k2) (H3)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k2) ^ 2) (2 * k2) (hn1)
      (by push_cast; ring) (hz1)
  have hz4 : (a + b * I.sin (e + f * x)) ^ (k1 - k2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H8) 1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + -1 * (2 *
      (k2 : 𝕜)) * 2⁻¹) (r := (a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) (k1 - k2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz5 : I.cos (e + f * x) ^ (2 * k2) = (I.cos (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.fn.tan_ne _ H6) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a + b * I.sin (e + f * x)) ^ (-k2) = ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      2 * (k2 : 𝕜) * 2⁻¹) (r := (a ^ k2) ^ 2 * (I.cos (e + f * x) ^ k2) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H3)) (pow_ne_zero _
      ((L.fn.tan_ne _ H6)))) (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k2 = 2 * k2 by ring, show (-1 : ℤ) * k2 = -k2 by ring, hz3, hz5, hz6])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k2 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k2 (L.fn.tan_ne _ H6))))) (inv_ne_zero ((zpow_ne_zero k2
      (L.pow.ne_zero _ _ H8))))⟩, hp3.1, ?_⟩
  have hx3 : (a + b * I.sin (e + f * x)) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H8))
  have hx4 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx5 : I.cos (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X1 ^ k2 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k2 = X6 at *
  generalize (a + b * X2) ^ k2 = X7 at *
  field_simp <;> ring

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
