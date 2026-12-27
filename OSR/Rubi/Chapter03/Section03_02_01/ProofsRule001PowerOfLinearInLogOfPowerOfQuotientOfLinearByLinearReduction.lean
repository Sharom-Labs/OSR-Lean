module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction with NeQ[b, 0] (numerically checked) -/
def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9043
  description := "rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.2.1 #1** with `b c - a d ≠ 0`, `b ≠ 0` and `p > 0`, over ℝ: `d/dx log (e ((a + b x)/(c + d x))ⁿ) = n (b c - a d) / ((a + b x)(c + d x))`. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body
    rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hm1] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have e1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body →
      ¬env "c" + env "d" * w = 0 ∧ 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ j := by
    intro w h
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at h
    first | exact h | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', hm1, hq1]
    exact ⟨hw', (hD w hw).1⟩
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at hw'
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hm1, hq0, hb0]
    first | exact hw' | exact ⟨hw', hb0⟩
  · simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hc0, hpos⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body = (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ q := by
      simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, eval, FieldInterpretation.real, hkn, hkp, hm1]
    set bi := (env "b")⁻¹ with hbi_def
    have hbb : env "b" * bi = 1 := by rw [hbi_def]; exact mul_inv_cancel₀ hb0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result) =
        fun w => (env "a" + env "b" * w) * (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ j)) ^ q * bi +
          -1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * bi * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hm1, hbi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
        (env "b" * (env "c" + env "d" * t)⁻¹ + (env "a" + env "b" * t) * (-env "d" / (env "c" + env "d" * t) ^ 2)) t :=
      hAd.mul (hCd.inv hc0)
    have hL := (Toolkit.hasDerivAt_log_monomial (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) j hpos).comp t hQ
    have hZ := mul_intCast_div_self_of_monomial_pos (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) j hpos
    have hA := (hL.const_mul (env "B")).const_add (env "A")
    have hAq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hA
    refine (((hAd.mul hAq).mul_const bi).add (hΦ'.const_mul (-1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * bi))).congr_deriv ?_
    simp only [Function.comp_def]
    have hL1 : (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ q =
        (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) *
          (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hC2 : -env "d" / (env "c" + env "d" * t) ^ 2 = -env "d" * (env "c" + env "d" * t)⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    have hCC : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ hc0
    rw [hL1, hC2]
    generalize (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) = L1
    generalize (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) = L
    generalize (j : ℝ) / ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) = Z at hZ ⊢
    generalize (env "c" + env "d" * t)⁻¹ = Ci at hZ hCC ⊢
    clear_value bi
    simp only [h_n, h_p] at hbb ⊢
    linear_combination (-env "B" * L1 * bi * (q : ℝ) * (Ci * env "a" * env "d" + Ci * env "b" * env "d" * t - env "b")) * hZ +
      (-env "B" * L1 * env "b" * bi * (j : ℝ) * (q : ℝ)) * hCC + (L * L1) * hbb

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.1 #1: lowering `p` by 1. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions
      rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result
      rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))
    (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => A + B * I.ln (e * P.pow ((a + b * v) * (c + d * v)⁻¹) n))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n)
    (lc.ln _ hbc.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => (a + b * v) * (c + d * v)⁻¹)
    hbb.self_of_nhds ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hba0))).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = P.pow
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p /
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = W1 at *
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p = W2 at *
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W3 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : (a + b * t) * (c + d * t)⁻¹ = z2 at *
  generalize hz4 : A + B * ln1 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz4
  grind

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
