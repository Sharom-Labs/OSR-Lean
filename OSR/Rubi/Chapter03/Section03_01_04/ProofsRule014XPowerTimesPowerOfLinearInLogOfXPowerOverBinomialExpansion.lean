module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "r", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 9041
  description := "rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:9" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #9** with `d ≠ 0`: `1 - e xʳ/(d + e xʳ) = d/(d + e xʳ)`.** -/
theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.conditions rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "m" + env "r") = some (mm + l) := (I.toInt?_eq _ _).2 (by rw [h_m, h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((t ^ mm * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (mm + l) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (env "d" + (env "e" * t ^ l))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body = ((t ^ mm * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (env "d" + (env "e" * t ^ l))⁻¹) := by
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hz : t ≠ 0 ∨ mm + l ≠ 0 ∨ mm = 0 ∧ l = 0 := by
      by_cases ht0 : t = 0
      · right
        have hm : 0 ≤ mm := by by_contra hm; simp_all
        have hl : 0 ≤ l := by by_contra hl; simp_all
        omega
      · exact Or.inl ht0
    rw [zpow_add' hz]
    have hA : (env "d" + (env "e" * t ^ l)) * (env "d" + (env "e" * t ^ l))⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l))⁻¹ = Ai at hA ⊢
    generalize t ^ mm = X
    generalize t ^ l = Xr at hA ⊢
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (-(X * Lp * di)) * hA + (X * Lp * Ai) * hd

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #9: splitting into two integrals. -/
theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.conditions
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hi3, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + r) :=
    (hba.and hbe).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbew := al.ne_zero _ _ hbe.self_of_nhds
  have hp1 : P.pow t (m + r) = P.pow t m * P.pow t r := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) hba.self_of_nhds hbe.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + r) = W2 at *
  generalize P.pow t m = W3 at *
  generalize P.pow t r = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz6 : d + e * W4 = z6 at *
  field_simp
  subst hz4 hz6
  grind

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_complex_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_real : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_real_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real_integer_exponents
