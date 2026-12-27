module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction with NeQ[Multiply[2, a, c, Add[p, 1]], 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "f", "g", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9111
  description := "rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction with NeQ[Multiply[2, a, c, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #16** with `2 a c (p + 1) ≠ 0`: the classical reduction of `p < -1`. -/
theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * env "c" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    exact ⟨fun h' => h (by omega), hW'⟩
  · simp only [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (2 * env "a" * env "c" * (env "p" + 1))⁻¹ with hu_def
    have hU : 2 * env "a" * env "c" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result) =
        fun w => (env "a" * (env "e" * env "f" + env "d" * env "g") + -1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g") * w) * u * (env "a" + env "c" * w ^ 2) ^ (q + 1) +
          -1 * (env "a" * env "e" * env "g" + -1 * env "c" * env "d" * env "f" * (2 * env "p" + 3)) * u * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1; push_cast; ring
    have hN : HasDerivAt (fun w => env "a" * (env "e" * env "f" + env "d" * env "g") + -1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g") * w)
        (-1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g")) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-1 * (env "c" * env "d" * env "f" + -1 * env "a" * env "e" * env "g"))).const_add (env "a" * (env "e" * env "f" + env "d" * env "g"))
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "d" + env "e" * t) * (env "f" + env "g" * t)) * hU

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #16: raising the exponent of a binomial quadratic. -/
theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t)).mul (hasDerivAt_line (a * (e * f + d * g))
      (-(c * d * f + -(a * e * g))) t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (2 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents
