module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.RuleLemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter02.Section02_03.Lemmas
import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

theorem Section02_03.weightedRecurrenceStep_exponential_splitting (I : FieldInterpretation K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f z a b v (n i j : ℤ), I.lnDefined f → I.lnDefined z →
      a*(v+b*I.ln z)=n → a*v=i → a*b*I.ln f=j → f^n=f^i*z^j) :
    WeightedRecurrenceStep I exponentialSplitRepairedRule.conditions uTimesExponentialOfAVPlusLogarithmTerm uTimesExponentialTimesPowerOfZ (.int 1) := by
  intro env guards x u src
  have g := guards conditionATimesVIsInteger (by simp [exponentialSplitRepairedRule])
  have k := guards conditionATimesBTimesLogarithmIsInteger (by simp [exponentialSplitRepairedRule])
  simp [Condition.Holds,Defined,eval] at g k
  obtain ⟨i,hi⟩ := g
  obtain ⟨hf,j,hj⟩ := k
  rcases hn : I.toInt? (env "a"*(env "v"+env "b"*I.ln (env "z"))) with _|n
  · simp [Defined,eval,assignmentWithUAndX,hn] at src
  simp [Defined,eval,assignmentWithUAndX,hn] at src
  have eq := law _ _ _ _ _ n i j hf src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hi) ((I.toInt?_eq ..).1 hj)
  simp [Defined,eval,assignmentWithUAndX,hn,hi,hj,hf,nonzero _ hf,nonzero _ src.1,eq]
  ring

theorem Section02_03.complex_zpow_eq_zpow_mul_zpow_of_log (f z a b v : ℂ) (n i j : ℤ) (hf : f≠0) (hz : z≠0)
    (hn : a*(v+b*Complex.log z)=n) (hi : a*v=i) (hj : a*b*Complex.log f=j) : f^n=f^i*z^j := by
  simpa [hn,hi,hj] using complex_cpow_add_mul_log f z a b v hf hz

/-- `rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate`, stated through its shared definition. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate : CalculusRule := { exponentialSplitRepairedRule with id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate" }

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate.Holds .complex := by
  show exponentialSplitRepairedRule.Holds .complex
  exact rewriting_holds_of_weighted_recurrence
    (Section02_03.weightedRecurrenceStep_exponential_splitting .complex (fun _ h => h) Section02_03.complex_zpow_eq_zpow_mul_zpow_of_log)

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate.Holds .real := by
  show exponentialSplitRepairedRule.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section02_03.weightedRecurrenceStep_exponential_splitting .real (fun _ h => h.ne') (by
  intro f z a b v n i j hf hz hn hi hj
  change 0<f at hf
  change 0<z at hz
  change a*(v+b*Real.log z)=n at hn
  change a*b*Real.log f=j at hj
  apply Complex.ofReal_injective
  push_cast
  apply Section02_03.complex_zpow_eq_zpow_mul_zpow_of_log (f:ℂ) (z:ℂ) (a:ℂ) (b:ℂ) (v:ℂ) n i j (by exact_mod_cast hf.ne') (by exact_mod_cast hz.ne')
  · rw [← Complex.ofReal_log hz.le];exact_mod_cast hn
  · exact_mod_cast hi
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hj))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Section02_03.exponential_split_not_holds_of_noninteger_exponents (I : FieldInterpretation K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    ¬ ReductionHolds I "x" rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting.conditions Toolkit.uTimesExponentialOfAVPlusLogarithmTerm rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting.result rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting.integrals := by
  intro valid
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have base : E ≠ 1 := by
    rintro rfl
    simp [h1.2] at he
  let env := Toolkit.sampleWithGivenFZV E 1 0
  have bad : ¬ Toolkit.conditionATimesBTimesLogarithmIsInteger.Holds I env := by
    simpa [env,Condition.Holds,Toolkit.sampleWithGivenFZV,Defined,eval,he.1,he.2] using Toolkit.not_exists_toInt_half I
  have src : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.uTimesExponentialOfAVPlusLogarithmTerm := by
    filter_upwards with z
    simp [env,Toolkit.sampleWithGivenFZV,Defined,eval,h1.1,h1.2,zero]
  exact bad (Toolkit.exponential_split_conditions_necessary I env 0 ((valid env (by simp [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting,env,Toolkit.sampleWithGivenFZV,Condition.Holds, Defined, eval,base]) 0 src).1 ("I1",Toolkit.uTimesExponentialTimesPowerOfZ) (by simp [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting])).self_of_nhds).2

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting_not_holds_real_integer_exponents : ¬ rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting.Holds .real := Section02_03.exponential_split_not_holds_of_noninteger_exponents .real (Real.exp (1/2))
  (by norm_num [FieldInterpretation.real]) (by simp [FieldInterpretation.real, Real.exp_pos])

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting_not_holds_complex_integer_exponents : ¬ rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting.Holds .complex := Section02_03.exponential_split_not_holds_of_noninteger_exponents .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [FieldInterpretation.complex]) (by
    change ((Real.exp (1/2):ℝ):ℂ)≠0 ∧ Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num [Real.exp_ne_zero])

theorem Section02_03.exponential_split_applies_with_integrand_one (I : FieldInterpretation K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈Toolkit.exponentialSplitRepairedRule.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.uTimesExponentialOfAVPlusLogarithmTerm) ∧ eval I env Toolkit.uTimesExponentialOfAVPlusLogarithmTerm=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [Toolkit.exponentialSplitRepairedRule,Condition.Holds,Defined,eval,h1.1,h1.2,zero,one]
  · filter_upwards with z
    simp [Defined,eval,h1.1,h1.2,one]
  · simp [eval,h1.2,one]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting _root_.OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting
  _root_.OSR.Rubi.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy
  _root_.OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction
  _root_.OSR.Rubi.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction _root_.OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting _root_.OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting
  _root_.OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #83: an exponent that contains a logarithm. -/
theorem Section02_03.exponential_split_repaired_holdsOffAllCuts (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    ReductionHoldsForAllExponents I P "x" Toolkit.exponentialSplitRepairedRule.conditions Toolkit.exponentialSplitRepairedRule.body
      Toolkit.exponentialSplitRepairedRule.result Toolkit.exponentialSplitRepairedRule.integrals := by
  intro env hcs t hF
  simp [Toolkit.exponentialSplitRepairedRule, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "u" = u, env "v" = v, env "z" = z at *
  obtain ⟨⟨i, hi⟩, hLF, j, hj⟩ := hcs
  have hi' := (I.toInt?_eq _ _).1 hi
  have hj' := (I.toInt?_eq _ _).1 hj
  obtain ⟨hLz, -⟩ := hF
  obtain ⟨hz0, -⟩ := (laws z).1 hLz
  obtain ⟨hF0, -⟩ := (laws F).1 hLF
  refine ⟨⟨hi' ▸ K.int_defined F i hF0, hLF, hj' ▸ K.int_defined z j hz0⟩, fun Φ h1 => ?_⟩
  have h2 : P.pow F (a * v + a * b * I.ln z) = P.pow F (a * v) * P.pow z (a * b * I.ln F) :=
    ((laws z).1 hLz).2.2.2 F hLF _ _ _ (by ring)
  rw [show a * (v + b * I.ln z) = a * v + a * b * I.ln z by ring, h2, ← mul_assoc]
  exact h1

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate_holds_real : rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show Toolkit.exponentialSplitRepairedRule.HoldsOffAllCuts .real
  exact Section02_03.exponential_split_repaired_holdsOffAllCuts FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_exponential_base_laws

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate.HoldsOffAllCuts .complex := by
  show Toolkit.exponentialSplitRepairedRule.HoldsOffAllCuts .complex
  exact Section02_03.exponential_split_repaired_holdsOffAllCuts FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_exponential_base_laws

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate_holds_complex :
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro env hc t ht
  have hF := (hc Toolkit.conditionATimesBTimesLogarithmIsInteger (List.mem_cons_of_mem _ List.mem_cons_self)).1.2.2
  simp [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate, Toolkit.exponentialSplitRepairedRule,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    evalWithPowers, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex,
    assignmentWithIntegralValues] at ht hF ⊢
  obtain ⟨hz, hF'⟩ := ht
  refine ⟨⟨hF', hz⟩, fun Φ hΦ => ?_⟩
  rw [Toolkit.complex_cpow_add_mul_log _ _ _ _ _ hF hz, ← mul_assoc]
  exact hΦ

/-- The splitting rule applies at the negative base `F = -2`. -/
theorem exponential_split_negative_base_instance :
    let r := rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate
    let env : String → ℂ := fun k => if k = "F" then -2 else if k = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts .complex .complex .complex r.varyingVariables env r.body := by
  norm_num [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingNondegenerate, Toolkit.exponentialSplitRepairedRule,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    ConditionHoldsWithPrincipalValues, evalWithPowers, PrincipalDomain.complex, FieldInterpretation.complex,
    PowerExtension.complex, intValue?_eq_some_iff]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #63: rewriting as the same integral. -/
theorem rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.conditions
      rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.body rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.result
      rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting_holds_real : rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .real :=
  rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting_holds_complex : rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 2.3 #67: splitting into two integrals. -/
theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.conditions
      rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.body rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.result
      rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.exp x + P.pow x m) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.exp v + P.pow v m) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => v) (fc.exp _) (hasDerivAt_id' t)).fun_add
    (K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)))).mul_const
    _).fun_neg).fun_add h1).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.exp t + P.pow t m) (n + 1) = P.pow (I.exp t + P.pow t m) n *
    (I.exp t + P.pow t m) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.exp t + P.pow t m) (n + 1) = W1 at *
  generalize P.pow (I.exp t + P.pow t m) n = W2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t m = W4 at *
  have hex4 := fc.exp_ne t
  generalize I.exp t = ex1 at *
  generalize hz2 : ex1 + W4 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction_holds_real : rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .real :=
  rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction_holds_complex : rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 2.3 #72: rewriting as the same integral. -/
theorem rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.conditions
      rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.body rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.result
      rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated_holds_real : rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated_holds_complex : rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["f"] (by decide) <|
  rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 2.3 #78: rewriting as the same integral. -/
theorem rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.body rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.result
      rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["f"] (by decide) <|
  rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.x rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.conditions rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.body rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.result
      rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.integrals rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "d" "e" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right_swapped (.linear_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0) rfl))) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (.app1 _ (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.int _) (by decide))))) (by decide))

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution .real :=
  rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCuts rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution .complex :=
  rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.x rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.conditions rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.body rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.result
      rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.integrals rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "d" "e" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right_swapped (.linear_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0) rfl))) (.pow
    (.var rfl) (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))))) (.int _) (by decide))) (by decide))

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution .real :=
  rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCuts rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution .complex :=
  rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule101FunctionTimesExpPowerRewriting.conditions rubi02_03Rule101FunctionTimesExpPowerRewriting.body rubi02_03Rule101FunctionTimesExpPowerRewriting.result rubi02_03Rule101FunctionTimesExpPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule101FunctionTimesExpPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v0" = v0, env "v1" = v1, env "b" = b,
      env "w0" = w0, env "w1" = w1, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := (k1 : 𝕜) * (v0 + v1 * x)) (r := P.pow F (v0 + v1
      * x) ^ k1) k1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := F) (e := w0 + w1 * x + -1 * (v0 + v1 * x)) (r := P.pow F (w0 + w1
      * x) * (P.pow F (v0 + v1 * x))⁻¹) 1 (-1) 0 H8 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow F (v0 + v1 * x) + b * P.pow F (w0 + w1
      * x)) (e := (k1 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a * P.pow F (v0 + v1 * x) + b * P.pow F (w0 + w1 * x) = (P.pow F (v0 + v1 * x)
          * a + P.pow F (w0 + w1 * x) * b) by ring, ])
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn2 : a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) = ((P.pow F (v0 + v1
        * x) * a + P.pow F (w0 + w1 * x) * b)) / (P.pow F (v0 + v1
        * x)) by (generalize P.pow F (w0 + w1 * x) = X2 at *; generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow F (v0 + v1 * x) ^ (-k1) = (P.pow F (v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1
      * x))⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * a + P.pow F (w0 + w1 * x)
      * b) ^ k1 * (P.pow F (v0 + v1 * x) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow F (w0 + w1 * x) * (P.pow F (v0 + v1 * x))⁻¹) = (P.pow F (v0 + v1
          * x) * a + P.pow F (w0 + w1 * x) * b) * P.pow F (v0 + v1
          * x) ^ (-1 : ℤ) by (generalize P.pow F (w0 + w1 * x) = X2 at *; generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow F (v0 + v1 * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow F (v0 + v1 * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize P.pow F (w0 + w1 * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * a + X2 * b) ^ k1 = X4 at *
  field_simp

theorem rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_real : rubi02_03Rule101FunctionTimesExpPowerRewriting.HoldsForAllExponents .real := rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_off_all_cuts : rubi02_03Rule101FunctionTimesExpPowerRewriting.HoldsOffAllCuts .complex := rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_complex : rubi02_03Rule101FunctionTimesExpPowerRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_off_all_cuts

/-- RUBI 2.3 #81, with F > 0. -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.var "v")))))]
  independent := ["u", "a", "F", "v", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.var "F") (.int 0)]
  priority := 203404
  description := "RUBI 2.3 #81"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81" "2 Exponentials/2.3 Miscellaneous exponentials.m#81"

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.conditions rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.body rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.result rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v" = v, env "n" = n at *
  obtain ⟨-, -, -, -, -, hF0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.powDefined_of_pos (p := n * v) hF0
  have h4 := L.pow_ne h3
  exact ⟨h3, ⟨⟨h1, h2⟩, h3, h4⟩, by field_simp⟩


theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_real : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.HoldsForAllExponents .real := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate.HoldsOffAllCuts .complex := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule102FunctionTimesExpPowerRewriting.conditions rubi02_03Rule102FunctionTimesExpPowerRewriting.body rubi02_03Rule102FunctionTimesExpPowerRewriting.result rubi02_03Rule102FunctionTimesExpPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi02_03Rule102FunctionTimesExpPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hN ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v0" = v0, env "v1" = v1, env "b" = b,
      env "G" = G, env "w0" = w0, env "w1" = w1, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -, hv1, hw1, -⟩ := hc
  obtain ⟨hF1, hF2⟩ := L.base F v0 v1 x hv1 (hN.mono fun _ h => h.1.1.1)
  obtain ⟨hG1, hG2⟩ := L.base G w0 w1 x hw1 (hN.mono fun _ h => h.1.1.2)
  have h3 := L.pow.ne_zero _ _ hN.self_of_nhds.1.2
  rw [(hF2 _).2, (hG2 _).2] at h3
  have h4 : a * I.exp (I.ln F * (v0 + v1 * x)) + b * I.exp (I.ln G * (w0 + w1 * x)) =
      I.exp (I.ln F * (v0 + v1 * x)) *
        (a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x))) := by
    rw [show I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x) =
      I.ln G * (w0 + w1 * x) + -(I.ln F * (v0 + v1 * x)) by ring, L.fn.exp_add, L.fn.exp_neg]
    have h5 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
    field_simp
  have h6 : a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x)) ≠ 0 :=
    fun h => h3 (by rw [h4, h, mul_zero])
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h6 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  rw [(hF2 (v0 + v1 * x)).2, (hG2 _).2, (hF2 (k * (v0 + v1 * x))).2, p1.2, p2.2, h4, mul_zpow,
    show I.ln F * (k * (v0 + v1 * x)) = k * (I.ln F * (v0 + v1 * x)) by ring, L.exp_int_mul]
  exact ⟨⟨(hF2 _).1, ⟨hG1, hF1⟩, p1.1⟩, by ring⟩

theorem rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_real : rubi02_03Rule102FunctionTimesExpPowerRewriting.HoldsForAllExponents .real := rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_off_all_cuts : rubi02_03Rule102FunctionTimesExpPowerRewriting.HoldsOffAllCuts .complex := rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_complex : rubi02_03Rule102FunctionTimesExpPowerRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule095LogOfBinomialInExpReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule095LogOfBinomialInExpReduction.conditions rubi02_03Rule095LogOfBinomialInExpReduction.body rubi02_03Rule095LogOfBinomialInExpReduction.result rubi02_03Rule095LogOfBinomialInExpReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule095LogOfBinomialInExpReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule095LogOfBinomialInExpReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := P.pow F (e * (c + d * x))) (e := n + -1) (r := P.pow (P.pow F (e
      * (c + d * x))) n * (P.pow F (e * (c + d * x)))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.1) (Or.inl hn1)
  refine ⟨⟨⟨H7, H8⟩, ⟨H7, H8⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hb1⟩,
      ⟨fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (e * (c + d * x)) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : a + b * P.pow (P.pow F (e * (c + d * x))) n ≠ 0 := (lc.ln_ne _ H9)
  generalize P.pow F (e * (c + d * x)) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln (a + b * X2) = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule095LogOfBinomialInExpReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule095LogOfBinomialInExpReduction.heads rubi02_03Rule095LogOfBinomialInExpReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule095LogOfBinomialInExpReduction.heads], fun E _ =>
    rubi02_03Rule095LogOfBinomialInExpReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ExponentialBaseLaws.real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi02_03Rule095LogOfBinomialInExpReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule095LogOfBinomialInExpReduction.heads rubi02_03Rule095LogOfBinomialInExpReduction .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["e"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi02_03Rule095LogOfBinomialInExpReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi02_03Rule095LogOfBinomialInExpReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ExponentialBaseLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
