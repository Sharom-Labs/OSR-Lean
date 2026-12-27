module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_01_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_not_holds_real_integer_exponents : ¬ rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.result rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo true false) (1/2) Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.1 Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.2.1
  exact ⟨rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals[0]!, by simp [rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction],Toolkit.false_of_arcsinh_log_weight_residual_defined _ Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.1 (1/2)⟩

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19053
  description := "RUBI 7.1.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.conditions
    rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals
    rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hn] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs "x" "I1" t =
      Real.arsinh (env "c" * t) := by
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real]
    · filter_upwards with u
      simp [Defined, eval, FieldInterpretation.real, hkn, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            Real.tanh (Real.arsinh (env "c" * t))) (Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_arsinh_mul (env "c") t)).const_mul (env "e")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result) =
          fun w => (env "e")⁻¹ * Φ "I1" (Real.arsinh (env "c" * w)) := by
        funext w
        simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body =
          t * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            (env "d" + env "e" * t ^ 2)⁻¹ := by
        simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hQ : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hS2 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 :=
        Real.sq_sqrt hQ.le
      have hcz : env "c" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      have hd : env "d" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, mul_pow, hrel]
      have hD1 : env "d" + env "c" ^ 2 * env "d" * t ^ 2 ≠ 0 := by rwa [hrel] at hD0
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 + env "c" ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
      field_simp
      rw [hS2]

end

/-! Substitutions with a factor that is constant over ℝ -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.result rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + (c * x) ^ 2 : 𝕜) = 1 + c ^ 2 * x ^ 2 from by ring]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination d * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜)) (r := d ^ k1 * (c ^ 2 * x ^ 2 + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hn2 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hb1 : (1 + c ^ 2 * x ^ 2) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := by
    rw [show 1 + c ^ 2 * x ^ 2 = (c ^ 2 * x ^ 2 + 1) by ring, hz2]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + c ^ 2 * x ^ 2) 2 * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1)) hn2)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arcsinh ic H6 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-((c ^ 2 * x ^ 2 + 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + c ^ 2 * x ^ 2) 2 * (c ^ 2 * x ^ 2 + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1) hn2)
  have hn3 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize d ^ k1 = X1 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k1 = X2 at *
  generalize I.root (1 + c ^ 2 * x ^ 2) 2 = X3 at *
  generalize I.fn .arcsinh (c * x) = X4 at *
  generalize eD1 : c ^ 2 * x ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_real : rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.HoldsForAllExponents .real := rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_complex : rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end

end OSR.Rubi
