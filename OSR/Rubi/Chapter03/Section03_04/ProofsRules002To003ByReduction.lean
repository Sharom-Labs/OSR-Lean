module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction with NeQ[d, 0] (numerically checked) -/
def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "p")) (.var "q")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9062
  description := "rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.4 #2** with `d ≠ 0` and `q > 0`, over ℝ: `d/dx log (c (d + e/x)^p) = -e p / (x (d x + e))`. -/
theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.conditions rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body
    rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate])
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hm1] at h
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkq, hm1] at h
  have h_p : env "p" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_q] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have e1 : intValue? (env "q" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e1' : intValue? (env "q" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body →
      (¬w = 0 ∧ (j < 0 → ¬env "d" + env "e" * w⁻¹ = 0)) ∧ 0 < env "c" * (env "d" + env "e" * w⁻¹) ^ j := by
    intro w h
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkq, hm1, hq0] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, hkp, e1, e1', hm1, hq1]
    exact ⟨hD w hw, (hD w hw).1.1⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hm1, hq0, hd0]
    exact hD w hw
  · simp only [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨ht0, -⟩, hpos⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) * t⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q := by
      simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkp, hkq, hm1]
    set di := (env "d")⁻¹ with hdi_def
    have hdd : env "d" * di = 1 := by rw [hdi_def]; exact mul_inv_cancel₀ hd0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result) =
        fun w => (env "e" + env "d" * w) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j)) ^ q * di +
          env "b" * env "e" * env "p" * env "q" * di * Φ "I1" w := by
      funext w
      simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hm1, hdi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hB : HasDerivAt (fun w => env "d" + env "e" * w⁻¹) (env "e" * (-(t ^ 2)⁻¹)) t :=
      ((hasDerivAt_inv ht0).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t⁻¹) j hpos).comp t hB
    have hZ := mul_intCast_div_self_of_monomial_pos (env "c") (env "d" + env "e" * t⁻¹) j hpos
    have hA : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j))
        (env "b" * ((j : ℝ) / (env "d" + env "e" * t⁻¹) * (env "e" * (-(t ^ 2)⁻¹)))) t :=
      (hL.const_mul (env "b")).const_add (env "a")
    have hAq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hA
    have hlin : HasDerivAt (fun w => env "e" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "e")
    refine (((hlin.mul hAq).mul_const di).add (hΦ'.const_mul (env "b" * env "e" * env "p" * env "q" * di))).congr_deriv ?_
    simp only [Function.comp_def]
    have hAq1 : (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q =
        (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) *
          (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have ht2 : (t ^ 2)⁻¹ = t⁻¹ ^ 2 := by rw [inv_pow]
    have hT : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [hAq1, ht2]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) = Aq1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) = A
    generalize (j : ℝ) / (env "d" + env "e" * t⁻¹) = Z at hZ ⊢
    generalize t⁻¹ = Ti at hZ hT ⊢
    clear_value di
    simp only [h_p, h_q] at hdd ⊢
    linear_combination (-Aq1 * env "b" * di * (q : ℝ) * (Ti * env "d" * t + Ti * env "e" - env "d")) * hZ +
      (-Aq1 * env "b" * env "d" * di * (q : ℝ) * (-Z * env "d" + (j : ℝ))) * hT + (A * Aq1) * hdd

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.4 #2: lowering `q` by 1. -/
theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.conditions
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v⁻¹) p) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v⁻¹) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_inv hba0).const_mul _).const_add _)).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize P.pow (d + e * t⁻¹) p = W3 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_real : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule002LogOfBinomialPowerReduction.conditions rubi03_04Rule002LogOfBinomialPowerReduction.body rubi03_04Rule002LogOfBinomialPowerReduction.result rubi03_04Rule002LogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule002LogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule002LogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReduction.heads rubi03_04Rule002LogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReduction.heads rubi03_04Rule002LogOfBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
