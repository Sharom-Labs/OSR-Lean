module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_07_06.Lemmas.PartsForIntegerPowers
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section04_07_06.mem_slitPlane_of_eventually_mem_slitPlane_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10605
  description := "RUBI 4.7.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#19"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.conditions
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.body rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.result
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.cot (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.cot (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.cot (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.cot (c + d * t)) n * (a + b * I.fn UnaryOperation.cot (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (cs1 * sn1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_off_all_cuts : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.7.6 #19 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.conditions rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.body
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.result rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hsin := fc.cot_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_fieldInterpretation_cot fc hsin).comp t (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .cot (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹))))
    (Section04_07_06.hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_complex_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_complex : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_real : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_real_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real_integer_exponents
