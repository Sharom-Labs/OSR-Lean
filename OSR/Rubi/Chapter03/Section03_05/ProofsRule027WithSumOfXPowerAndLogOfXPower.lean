module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.RuleLemmas
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter03.Section03_05.Lemmas
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3870
  description := "RUBI 3.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20" "3 Logarithms/3.5 Miscellaneous logarithms.m#20"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit
open OSR.Toolkit

/-- The nonzero denominator in the parent implies that e=0 also forces d=0. -/
def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase : CalculusRule := { rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate with
  id := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.id ++ "ZeroScaleCase"
  conditions := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions ++ [.eq (.var "e") (.int 0)] }

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_complex_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.Holds .complex := by
  intro env guards t source
  have he := guards (.eq (.var "e") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase])
  have hg := guards _ (show rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions[3]! ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions by
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  have hrel := guards _ (show rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions[2]! ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions by
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex] at he hg hrel
  have hd : env "d" = 0 := by simp [he,hg.1.1.1,hg.1.1.2,hg.1.2] at hrel; tauto
  constructor
  · filter_upwards [source] with z hz
    rcases hp : intValue? (env "p") with _ | k
    · simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hp] at hz
    have hu := Section03_05.complex_intValue_add_one hp
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hp,hu] at hz ⊢
    grind
  · simpa [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,eval,FieldInterpretation.complex,he,hd] using
      (hasDerivAt_const t (0:ℂ))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Section03_05.log_swap_applies_with_integrand_one (I : FieldInterpretation K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈Toolkit.logarithmSwapRepairedRule.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.logarithmSwapRepairedRule.body) ∧
      eval I env Toolkit.logarithmSwapRepairedRule.body=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Condition.Holds,Defined,eval,h1.1,h1.2,zero]
  · filter_upwards with z
    simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,h1.1,h1.2,zero]
  · simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,eval,h1.2,zero]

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
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hq] at h
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  rcases hr : FieldInterpretation.real.toInt? (env "r") with _ | r
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hr] at h
  have er := (FieldInterpretation.real.toInt?_eq _ _).mp hr
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "q" + (-1))) = some (q - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [eq]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hrq : r = q - 1 := by
    have hr : (r:ℝ) = q-1 := by rw [← er, ← eq]; linarith
    exact_mod_cast hr
  have g1 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have hlog : 0 < ((env "c" * ((t) ^ (n)))) := by
    change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * ((t) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : DerivativeLaws.real.lnOk ((env "c" * ((t) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have ht : t ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : p<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S5 : (p + 1)<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 := by
    intro h
    negativeDomain src3
  have od3S5 : (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd3S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S5 od3S5
  have src4 : q<0 → (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd4S4 : q<0 → (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src4
  have od4S4 : (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))≠0 ∨ 0 ≤ q := by by_cases h : q<0; exact Or.inl (nd4S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd4S4 od4S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, derivativeExpr]
    rw [hrq]
    generalize (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))^p = P
    have wm := cast_succ_mul_zpow_succ (t) (m-1)
    rw [show m-1+1=m by omega, ← em] at wm
    have wn := cast_succ_mul_zpow_succ (t) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize t^(m-1) = M0 at wm ⊢
    generalize t^m = M at wm ⊢
    generalize t^(n-1) = N0 at wn ⊢
    generalize t^n = N at wn hnzlog logRight ⊢
    generalize (FieldInterpretation.real.ln (env "c"*N))^(q-1) = L0 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi35r20Nondeg_counterexample_complex. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result
  let env : String → ℂ := fun s => if s="b" ∨ s="e" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  simpa [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.complex, env, in1, i0, i1, i2] using hc

end

section
open OSR OSR.Calculus

/-- integration.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result from rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.5 #20: closed form. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.5 #20: closed form. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.result := by
  intro env hcs t hF
  simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, he3⟩ := hcs
  subst he1
  subst he3
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.HoldsForAllExponents .real :=
  rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section

open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #27 over ℂ: with a = q = 3, r = 2 and the other parameters 1 the result jumps
at x = -1, on the branch cut of the logarithm. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_not_holds_complex_integer_exponents : ¬ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.Holds .complex := by
  intro rule
  let env : String → ℂ := fun s => if s = "q" ∨ s = "a" then 3 else if s = "r" then 2 else 1
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℂ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w)
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.body := by
    filter_upwards [isOpen_ne.mem_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with w hw
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, Defined, eval, FieldInterpretation.complex, env, im, i1, i2, i3, hw]
  have hc := (rule env (by
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]) (-1)
      src).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (3 * z.1 + z.2 ^ 3) ^ 2 * 6⁻¹
  have hP : ContinuousAt (fun z => P (z, Complex.log z)) (-1) := by
    convert hc using 1
    funext z
    norm_num [P, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, eval, FieldInterpretation.complex, env, im, i1, i2, i3]
  have h := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hP
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (Real.pi : ℂ) ^ 3 * Complex.I = 0 := by
    have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have e1 : ((Real.pi : ℂ) * Complex.I) ^ 3 = -(Real.pi : ℂ) ^ 3 * Complex.I := by
      rw [mul_pow, hI]; ring
    have e2 : (-((Real.pi : ℂ) * Complex.I)) ^ 3 = (Real.pi : ℂ) ^ 3 * Complex.I := by
      rw [show (-((Real.pi : ℂ) * Complex.I)) ^ 3 = -((Real.pi : ℂ) * Complex.I) ^ 3 by ring, e1]
      ring
    simp only [P, e1, e2] at h
    linear_combination (1 / 2 : ℂ) * h
  exact (mul_ne_zero (pow_ne_zero 3 hpi) Complex.I_ne_zero) h2

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h5 := h (.ne (.var "q") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h5 := h (.ne (.var "q") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents
