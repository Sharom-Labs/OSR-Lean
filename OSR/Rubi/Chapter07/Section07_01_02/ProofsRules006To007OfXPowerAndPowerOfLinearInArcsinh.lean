module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19632
  description := "RUBI 7.1.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:6" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs
  intro env hc t hF
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hW : env "b" * env "c" ^ (j + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1))))
      (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, em1, hj1] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hcz : env "c" ≠ 0 := by
    intro h; apply hW; rw [h, zero_zpow _ (by omega), mul_zero]
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0) := by
    intro w h
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hj0] at h
    exact h
  have h0 := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arsinh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arsinh (env "c" * t) := by
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkn, hkm, hj0, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, em1, hj1, hW]
    · simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arsinh (env "c" * t)) * (env "b")⁻¹ =
          Real.arsinh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k * (env "c" * t) ^ j *
            Real.sqrt (1 + env "c" ^ 2 * t ^ 2))
          (env "a" + env "b" * Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, hkm, Toolkit.intValue_real_neg_one, harg, mul_pow,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b" * env "c" ^ (j + 1))⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result) =
          fun w => (env "b" * env "c" ^ (j + 1))⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arsinh (env "c" * w)) := by
        funext w
        simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body =
          t ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
        simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, hkm]
      rw [hEF, mul_zpow, zpow_add_one₀ hcz]
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hcj : env "c" ^ j ≠ 0 := zpow_ne_zero j hcz
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize env "c" ^ j = C at hcj ⊢
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.2 #6: rewriting as another integral. -/
theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hpc3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hpc30 := K.ne_zero _ _ hpc3
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hbi : P.powDefined (c * t) m :=
    K.defined_of_toInt?_of_ne_zero (by grind) hi1
  have hbi0 := K.ne_zero _ _ hbi
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 c :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base c t m hmi hbi hba.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hme1 : P.powDefined c (m + 1) := K.defined_of_eq_add_int (1) hme (by push_cast; ring)
  have hti1 : I.fn UnaryOperation.sinh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsinh (c * t) by
      grind]
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hti2 : I.fn UnaryOperation.cosh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹) = I.root
    (1 + (c * t) ^ 2) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsinh (c * t) by
      grind]
    exact (iv.cosh_arcsinh _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), P.powDefined
    (I.fn UnaryOperation.sinh (-(a * b⁻¹) + x * b⁻¹)) m :=
    (hasDerivAt_fun_comp (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.sinh _)
      (((hasDerivAt_id' (a + b * I.fn UnaryOperation.arcsinh (c * t))).mul_const _).const_add
      _)).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (I.fn UnaryOperation.sinh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹)) m
      rw [hti1]
      exact hbi))
  have hu4 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).congr_deriv ?_
  simp only [hti1, hti2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hme0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  simp only [hmp]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbbr4 hbbs4 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow c (m + 1) = W2 at *
  generalize P.pow (c * t) m = W3 at *
  generalize P.pow c m = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  have hbi_c : c ≠ 0 := by
    rintro rfl
    simp at hbi0
  have hbi_t : t ≠ 0 := by
    rintro rfl
    simp at hbi0
  field_simp

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real
    TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_off_all_cuts : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.2 #7: rewriting as the same integral. -/
theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real_integer_exponents : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents
