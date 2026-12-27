module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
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

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with NeQ[d, 0] (numerically checked) -/
def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9028
  description := "rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:5" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction** with `d ≠ 0` and `p > 0`, over ℝ:
`d/dx [x / (d (d + e x))] = 1/(d + e x)²` and `x (n/x) = n`. -/
theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.conditions rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.result rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate])
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hg
    rw [hp] at hg; exact_mod_cast hg
  have e1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ env "d" + env "e" * w ≠ 0 := by
    intro w h
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, h2, hm1] at h
    first | exact ⟨h.1.1, h.2⟩ | exact ⟨h.1, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    exact ⟨⟨h1, fun h => absurd h (by omega)⟩, h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkn, hm1]
    first | exact ⟨⟨⟨h1, fun h => absurd h (by omega)⟩, hd0, h2'⟩, hd0⟩ | exact ⟨⟨h1, fun h => absurd h (by omega)⟩, hd0, h2'⟩
  · simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨-, hc0⟩, hD0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q * ((env "d" + env "e" * t) ^ 2)⁻¹ := by
      simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, eval, FieldInterpretation.real, hkp, hkn, h2, hm1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ q * (env "d" * (env "d" + env "e" * w))⁻¹ +
          -1 * env "b" * env "n" * env "p" * (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkn, hm1]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hP := (hasDerivAt_zpow q _ (Or.inr hq.le)).comp t hd1
    have hC : HasDerivAt (fun w => env "d" * (env "d" + env "e" * w)) (env "d" * env "e") t := by
      have := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hCi := hC.inv (mul_ne_zero hd0 hD0)
    refine ((((hasDerivAt_id' t).mul hP).mul hCi).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id]
    have hLq : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hLq]
    have r1 : ((env "d" * (env "d" + env "e" * t)) ^ 2)⁻¹ = (env "d")⁻¹ ^ 2 * (env "d" + env "e" * t)⁻¹ ^ 2 := by
      rw [mul_pow, mul_inv, inv_pow, inv_pow]
    have r2 : (env "d" * (env "d" + env "e" * t))⁻¹ = (env "d")⁻¹ * (env "d" + env "e" * t)⁻¹ := mul_inv _ _
    have r3 : ((env "d" + env "e" * t) ^ 2)⁻¹ = (env "d" + env "e" * t)⁻¹ ^ 2 := (inv_pow _ _).symm
    rw [show -(env "d" * env "e") / (env "d" * (env "d" + env "e" * t)) ^ 2 =
        -(env "d" * env "e") * ((env "d")⁻¹ ^ 2 * (env "d" + env "e" * t)⁻¹ ^ 2) by rw [div_eq_mul_inv, r1], r2, r3]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have hdd := mul_inv_cancel₀ hd0
    have hDD := mul_inv_cancel₀ hD0
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q - 1) = Y
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    generalize (env "d" + env "e" * t)⁻¹ = Di at hDD ⊢
    simp only [hp, hn]
    linear_combination ((q : ℝ) * Y * env "b" * di * Di) * htX +
      (Y * (env "a" + env "b" * Lg) * Di * (Di - t * env "e" * di * Di)) * hdd -
      (Y * (env "a" + env "b" * Lg) * Di * di) * hDD

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨Hg1, H1, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e * (q + 1) ≠ 0 := by
    rw [show e * (q + 1) = e * (q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp1.1, ⟨H9, H10⟩, hp5.1⟩, (L.pow.ne_zero _ _ H9)⟩, ⟨⟨⟨⟨hp1.1, ⟨H9, H10⟩, H11⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
