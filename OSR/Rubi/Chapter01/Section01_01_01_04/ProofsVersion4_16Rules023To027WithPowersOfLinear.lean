module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Stated.Common
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.4 #24 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction_not_holds_real : ¬rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction h (by simp [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_04Version4_16Rule024LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction] at hΦ

end

section
open OSR OSR.Calculus

/-- `rubi1114r27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction with
    id := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.var "m") (.int 2)] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #27: lowering `m` by 3. -/
theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-3)) = P.pow (a + b * t) m / (a + b * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-2)) = W1 at *
  generalize P.pow (a + b * t) (m + (-3)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.conditions rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.body rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.result rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "f" = f, env "g" = g, env "h" = h₀, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, _⟩, H, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hr2 : e + f * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr3 : g + h₀ * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H2
  have hn1 : a + b * x ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x) 2 * h)
  have hn2 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H5 hr2))) ((L.root_ne_zero H6 hr3))) (hn1)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H5 hr2))) ((L.root_ne_zero H6 hr3))
  refine ⟨⟨⟨⟨⟨H7, H5⟩, H6⟩, hn2⟩, ⟨⟨H7, H5⟩, H6⟩, hn3⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩,
      ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H5 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H6 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (g + h₀ * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule023TwoSqrtsOfLinearOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.conditions rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.body rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.result rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -e - f * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (e + f * x) 2 * h + 1 * L.root_sq _ H7)
  have hn5 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn6 := L.ne_zero_of_root_ne_zero H8 hn5
  have hn7 : -g - h₀ * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn8 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (g + h₀ * x) 2 * h + 1 * L.root_sq _ H8)
  have hn9 : I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 by ring]
    exact mul_ne_zero (hn4) (hn8)
  refine ⟨⟨⟨⟨hr1, H6⟩, ⟨H7, H8⟩, hn9⟩, hr1, ⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn10 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn11 := L.ne_zero_of_root_ne_zero H6 hn10
  have hn12 : -c - d * x ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn13 : I.root (c + d * x) 2 ≠ 0 := fun h => hn12 (by
    linear_combination -I.root (c + d * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
