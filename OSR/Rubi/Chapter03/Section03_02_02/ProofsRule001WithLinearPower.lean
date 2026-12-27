module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n"))) (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int (-2)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 3770
  description := "RUBI 3.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1"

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
theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real_integer_exponents : rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result) (rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have negPred : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g2
  have g4 := hc (.gt (.var "m") (.int (-2))) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g4
  have G4 : ((-2):ℤ) < m := by
    change ((-2):ℝ) < env "m" at g4
    rw [em] at g4
    exact_mod_cast g4
  have g5 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g5
  have g6 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g6
  have hd := hF.self_of_nhds
  trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have hlog : 0 < ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := by
    change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : DerivativeLaws.real.lnOk ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have align : env "b"*(env "f" + env "g"*t) = env "g"*(env "a" + env "b"*t) := by linear_combination g1
  have align2 : env "d"*(env "h" + env "i"*t) = env "i"*(env "c" + env "d"*t) := by linear_combination g2
  have hV : (env "c" + env "d"*t) ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → ((env "f" + (env "g" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, derivativeExpr, negPred]
    have sy : (env "f" + env "g"*t)^(m+1) = (env "f" + env "g"*t)^m*(env "f" + env "g"*t) := by
      exact real_zpow_add_one_of_neg_imp_ne_zero src0
    simp only [sy]
    generalize (env "f" + env "g"*t)^m = Yp
    have wn := cast_succ_mul_zpow_succ (((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^(n-1) = N0 at wn ⊢
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^n = N at wn hnzlog logRight ⊢
    have hlin : env "b"*env "d"*(env "g"*(env "h"+env "i"*t)-env "i"*(env "f"+env "g"*t)) =
        env "i"*env "g"*(env "b"*env "c"-env "a"*env "d") := by
      linear_combination env "g"*env "b"*g2 - env "i"*env "d"*g1
    have hfac : env "b"*env "d"*(env "h"+env "i"*t)*(env "f"+env "g"*t) =
        env "i"*env "g"*(env "c"+env "d"*t)*(env "a"+env "b"*t) := by
      linear_combination (env "d"*(env "h"+env "i"*t))*align +
        (env "g"*(env "a"+env "b"*t))*align2
    have hv' : env "c" + t*env "d" ≠ 0 := by simpa only [mul_comm t _] using hV
    field_simp [hV] at wn
    field_simp [*]
    linear_combination Yp*N*(env "A"+env "B"*FieldInterpretation.real.ln (env "e"*N))*(env "c"+t*env "d")^2*hlin +
      Yp*env "B"*env "i"*env "g"*(env "c"+t*env "d")*(env "b"*env "c"-env "a"*env "d")*wn -
      Yp*env "B"*env "n"*N0*(env "b"*env "c"-env "a"*env "d")*hfac

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.2 #1: rewriting as another integral. -/
theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result
      rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, he1, he2, hi1, ho1, ⟨hn2, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => (a + b * v) * (c + d * v)⁻¹) hbc.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hbb0))).const_mul _)).const_mul
    _).const_add _)).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W1 at *
  generalize P.pow (f + g * t) (m + 1) = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (a + b * t) * (c + d * t)⁻¹ = z3 at *
  obtain rfl : f = a * g * b⁻¹ := by field_simp; linear_combination he1
  obtain rfl : h = c * i * d⁻¹ := by field_simp; linear_combination he2
  have hab : a + t * b ≠ 0 := by
    rw [mul_comm t b]
    exact left_ne_zero_of_mul hbc0
  have hab' : a + b * t ≠ 0 := left_ne_zero_of_mul hbc0
  have hee : e ≠ 0 := left_ne_zero_of_mul hbd0
  have hWW : W1 ≠ 0 := right_ne_zero_of_mul hbd0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real : rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_02_02Rule001LinearPowerTimesLinearTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
