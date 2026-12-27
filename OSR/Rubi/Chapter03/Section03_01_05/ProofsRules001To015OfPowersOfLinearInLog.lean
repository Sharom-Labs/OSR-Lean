module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "e")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.var "n"))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)]
  priority := 9518
  description := "RUBI 3.1.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.conditions rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.body rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result) (rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)) (by simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at g0
  have hd := hF.self_of_nhds
  trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at hd
  have hlog : 0 < ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := by
    change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : DerivativeLaws.real.lnOk ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have hroot : FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)) ≠ 0 := by clear * - hd; tauto
  have hrad : 0 < (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) hroot.symm)
  have hrootok : DerivativeLaws.real.rootOk ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) := hrad
  have hrad0 := hrad.le
  have hsquare : (FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)))^2 = (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sq_sqrt hrad.le
  have src0 : n<0 → ((env "d" + (env "e" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : n<0 → ((env "d" + (env "e" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "d" + (env "e" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef, derivativeExpr]
    have wn := cast_succ_mul_zpow_succ ((env "d"+env "e"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize (FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2))) = S at hroot hsquare ⊢
    generalize (env "d"+env "e"*t)^(n-1) = N0 at wn ⊢
    generalize (env "d"+env "e"*t)^n = N at hnzlog logRight wn hsquare ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9030
  description := "rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #13** with `d ≠ 0`: `1/x - e/(d + e x) = d/(x (d + e x))`.** -/
theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.conditions rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h0 := hF.self_of_nhds
  simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one]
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
  · exact Eventually.of_forall fun w => by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (env "d" + (env "e" * t))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body = ((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t * (env "d" + (env "e" * t)))⁻¹) := by
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [mul_inv]
    have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hD : (env "d" + (env "e" * t)) * (env "d" + (env "e" * t))⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t⁻¹ = xi at hx ⊢
    generalize (env "d" + (env "e" * t))⁻¹ = Di at hD ⊢
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Lp * xi * Di) * hd + (Lp * env "e" * di * Di) * hx - (Lp * di * xi) * hD

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.Holds .real :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.Holds .complex :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #13: splitting into two integrals. -/
theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.conditions
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ := hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * t = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.5 #1: rewriting as another integral. -/
theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.conditions
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.body rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n))
    (ic.root _ hbe.self_of_nhds hbfu0) (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbb.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize I.root (a + b * I.ln (c * P.pow (d + e * t) n)) 2 = z1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_real : rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_complex_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_real : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_real_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real_integer_exponents
