module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9925
  description := "RUBI 7.1.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#23"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.conditions rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hW'
  obtain ⟨he, hp1⟩ := hW'
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have ep1 : intValue? (env "p" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hDw := hD w hw
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hS.le, hS.ne']
    exact fun h => hDw (hj1' h)
  · filter_upwards [hF] with w hw
    have hDw := hD w hw
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hp1]
    exact fun h => hDw (hj1' h)
  · simp only [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (j + 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) * (2 * env "e" * (env "p" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) := by
      simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hD0 hj)
      · exact Or.inr (by omega)
    have hDq := (hasDerivAt_zpow (j + 1) _ hor).comp t (hasDerivAt_real_const_add_const_mul_sq (env "d") (env "e") t)
    refine (((hDq.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "d" + env "e" * t ^ 2) ^ j = R
    generalize (env "d" + env "e" * t ^ 2) ^ (j + 1) = R1
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.4 #23: raising `p` by 1. -/
theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.conditions
      rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result
      rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2] with x hba hbb hbbr2 hbbs2
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_off_all_cuts : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_complex : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor that is constant over ℝ -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_complex : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_real : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents
