module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9926
  description := "RUBI 7.1.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#11"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body
    rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hnlt : env "n" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
      (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))
      (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, hdpos.le] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hsd⟩, hn1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hn ▸ hnlt
    exact_mod_cast this
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body →
      env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by
    intro w h
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hj0, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  have hA0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, en1, hj1, hAw]
  · filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz,
      hsd, hn1, hj0, hAw, hdpos.le]
  · simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, en1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ j *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ +
          -(env "g" * env "m") * (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body =
        (env "f" + env "g" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      (Toolkit.hasDerivAt_real_linear (env "f") (env "g") t)
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hA0)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show k + 1 - 1 = k by ring, Section07_01.sqrt_add_mul_sq_eq_sqrt_mul_sqrt hrel hdpos.le t]
    have eP : (env "f" + env "g" * t) ^ j =
        (env "f" + env "g" * t) ^ (j - 1) * (env "f" + env "g" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" + env "g" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    have eA : (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1) =
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (env "a" + env "b" * Real.arsinh (env "c" * t)) := zpow_add_one₀ hA0 k
    rw [eP, eA]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "f" + env "g" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #11: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, ho2, hl1, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrd := rm.root_pos d (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hal1 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal1]
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (m + (-1)) = P.pow (f + g * t) m / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f + g * t) (m + (-1)) = W3 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize I.root d 2 = z4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
