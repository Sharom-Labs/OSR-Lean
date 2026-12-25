module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To096
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem Section06_07_09.weightedRecurrenceStep_ruleCoshSinhCombinationPowerToExponential (I : FieldInterpretation K)
    (plus : ∀ t, I.fn .cosh t+I.fn .sinh t=I.exp t)
    (minus : ∀ t, I.fn .cosh t-I.fn .sinh t=I.exp (-t)) :
    WeightedRecurrenceStep I expReduceWithConditionBNonzero.conditions expReduceWithConditionBNonzero.body expReduceWithConditionBNonzero.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have det := gs conditionASquaredEqualsBSquared (by simp [expReduceWithConditionBNonzero,ruleCoshSinhCombinationPowerToExponential,derivedRuleFromRubiFile])
  have hb := gs (.ne (variableExpression "b") (.int 0)) (by simp [expReduceWithConditionBNonzero])
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  simp [Condition.Holds,Defined,eval,it] at det hb
  have base := cosh_sinh_combination_eq_exp_of_sq_eq _ _ _ plus minus (env "a") (env "b") (env "v") (by linear_combination det) hb
  rcases hn : I.toInt? (env "n") with _|n
  · simp [expReduceWithConditionBNonzero,ruleCoshSinhCombinationPowerToExponential,derivedRuleFromRubiFile,assignmentWithUAndX,Defined,eval,hn] at src
  simp [expReduceWithConditionBNonzero,ruleCoshSinhCombinationPowerToExponential,derivedRuleFromRubiFile,assignmentWithUAndX,Defined,eval,hn,base] at src
  simpa [expReduceWithConditionBNonzero,ruleCoshSinhCombinationPowerToExponential,derivedRuleFromRubiFile,assignmentWithUAndX,Defined,eval,hn,base,ie,hb] using src.2

/-- `rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate`, stated through its shared definition. -/
def rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate : CalculusRule := { expReduceWithConditionBNonzero with id := "integration.rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate" }

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.Holds .real := by
  show expReduceWithConditionBNonzero.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleCoshSinhCombinationPowerToExponential .real Real.cosh_add_sinh Real.cosh_sub_sinh)

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.Holds .complex := by
  show expReduceWithConditionBNonzero.Holds .complex
  exact rewriting_holds_of_weighted_recurrence (Section06_07_09.weightedRecurrenceStep_ruleCoshSinhCombinationPowerToExponential .complex Complex.cosh_add_sinh Complex.cosh_sub_sinh)

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- `rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting`, stated through its shared definition, for every integer exponent. -/
def rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting : CalculusRule := {ruleSechPowerOverPowerOfCombination with
  id := "integration.rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting"
  conditions := [.int (.var "m"), .eq (.app2 .add (.var "m") (.var "n")) (.int 0)]}

/-- `rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting`, stated through its shared definition, for every integer exponent. -/
def rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting : CalculusRule := {ruleCschPowerOverPowerOfCombination with
  id := "integration.rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting"
  conditions := [.int (.var "m"), .eq (.app2 .add (.var "m") (.var "n")) (.int 0)]}

end

section
attribute [-simp] _root_.OSR.FractionalPower.toInt?_ofNat _root_.OSR.FractionalPower.toInt?_neg_ofNat _root_.OSR.FractionalPower.toInt?_one _root_.OSR.FractionalPower.toInt?_neg_one _root_.OSR.FractionalPower.toInt?_zero _root_.OSR.Toolkit.real_toInt?_neg_one _root_.OSR.Toolkit.real_toInt?_two _root_.OSR.Toolkit.real_toInt?_neg_two
open OSR OSR.Calculus Filter Topology

theorem Section06_07_09.ruleSechPowerOverPowerOfCombination_and_ruleCschPowerOverPowerOfCombination_apply_at_zero : Toolkit.RuleAppliesAtZeroWithNonzeroIntegrand .real Toolkit.ruleSechPowerOverPowerOfCombination ∧ Toolkit.RuleAppliesAtZeroWithNonzeroIntegrand .real Toolkit.ruleCschPowerOverPowerOfCombination := by
  have intc (n : ℤ) := (FieldInterpretation.real.toInt?_eq (n:ℝ) n).2 rfl
  have one : intValue? (1:ℝ)=some 1 := by simpa [FieldInterpretation.real] using intc 1
  have minus : intValue? (-1:ℝ)=some (-1) := by simpa [FieldInterpretation.real] using intc (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa [FieldInterpretation.real] using intc 0
  have ch := (Real.cosh_pos 1).ne'
  have sh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne'
  constructor
  all_goals
    refine ⟨Toolkit.sampleWithNNegativeAndBZero,?_,?_,?_⟩
    · norm_num [Toolkit.ruleSechPowerOverPowerOfCombination,Toolkit.ruleCschPowerOverPowerOfCombination,Toolkit.derivedRuleFromRubiFile,Toolkit.conditionsOppositeIntegerExponents,Toolkit.sampleWithNNegativeAndBZero,Condition.Holds,Defined,eval,FieldInterpretation.real,zero,minus]
    · filter_upwards with z
      simp_all [Toolkit.ruleSechPowerOverPowerOfCombination,Toolkit.ruleCschPowerOverPowerOfCombination,Toolkit.derivedRuleFromRubiFile,Toolkit.sampleWithNNegativeAndBZero,Defined,eval,FieldInterpretation.real]
    · simp [Toolkit.ruleSechPowerOverPowerOfCombination,Toolkit.ruleCschPowerOverPowerOfCombination,Toolkit.derivedRuleFromRubiFile,Toolkit.sampleWithNNegativeAndBZero,eval,FieldInterpretation.real,RealFunctions.sech,RealFunctions.csch,one,minus,ch,sh]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- `rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting`, stated through its shared definition. -/
def rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting : CalculusRule := { Toolkit.ruleCoshSinhCombinationPowerToExponential with
  id := "integration.rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting"
  conditions := Toolkit.ruleCoshSinhCombinationPowerToExponential.conditions ++
    [.ne (.var "u") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)] }

theorem Section06_07_09.ruleCoshSinhCombinationPowerToExponential_applies_at_zero (I : FieldInterpretation K) (ok : I.fnDefined .sinh 1 ∧ I.fnDefined .cosh 1) :
    Toolkit.RuleAppliesAtZeroWithNonzeroIntegrand I Toolkit.expReduceWithConditionBNonzero := by
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨Toolkit.sampleWithEqualABAndGivenN 1 0,?_,?_,?_⟩
  · simp [Toolkit.expReduceWithConditionBNonzero,Toolkit.ruleCoshSinhCombinationPowerToExponential,Toolkit.derivedRuleFromRubiFile,Condition.Holds,Defined,eval,Toolkit.sampleWithEqualABAndGivenN,it]
  · filter_upwards with z
    simp [Toolkit.expReduceWithConditionBNonzero,Toolkit.ruleCoshSinhCombinationPowerToExponential,Toolkit.derivedRuleFromRubiFile,Defined,eval,Toolkit.sampleWithEqualABAndGivenN,ok.1,ok.2,zero]
  · simp [Toolkit.expReduceWithConditionBNonzero,Toolkit.ruleCoshSinhCombinationPowerToExponential,Toolkit.derivedRuleFromRubiFile,eval,Toolkit.sampleWithEqualABAndGivenN,zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
theorem Section06_07_09.reductionHolds_constant_mul_integral {cs : List Condition} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["osrIntegral1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H) t := hΦ ("osrIntegral1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("osrIntegral1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "osrIntegral1"))) = fun v => eval I env K * Φ "osrIntegral1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact hΦ₁.const_mul _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def Section06_07_09.leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

theorem Section06_07_09.sech_sq_over_tanh_quadratic_eq_cosh_double (b c S C : ℝ) (circle : C^2-S^2=1) (hc : C ≠ 0)
    (hd : b+c*(S/C)^2 ≠ 0) : b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       C⁻¹^2*(b+c*(S/C)^2)⁻¹ = 2*(b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : b + -c + (b+c)*(C^2+S^2) = 2*C^2*(b+c*(S/C)^2) := by
    field_simp [hc]
    grobner
  rw [eq]
  generalize hq : b+c*(S/C)^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hd, ?_⟩
  field_simp

theorem Section06_07_09.csch_sq_over_coth_quadratic_eq_cosh_double (a b c S C : ℝ) (circle : C^2-S^2=1) (hs : S ≠ 0)
    (hd : c+b*(C/S)^2+a*S⁻¹^2 ≠ 0) : 2*a+b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       S⁻¹^2*(c+b*(C/S)^2+a*S⁻¹^2)⁻¹ = 2*(2*a+b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : 2*a+b + -c + (b+c)*(C^2+S^2) = 2*S^2*(c+b*(C/S)^2+a*S⁻¹^2) := by
    field_simp [hs]
    grobner
  rw [eq]
  generalize hq : c+b*(C/S)^2+a*S⁻¹^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) hd, ?_⟩
  field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 9919
  description := "RUBI 6.7.9 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#78"

/-- integration.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 9920
  description := "RUBI 6.7.9 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#79"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_real_integer_exponents : rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_complex_integer_exponents : rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_real_integer_exponents : rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_complex_integer_exponents : rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_real_integer_exponents : rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_complex_integer_exponents : rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_real_integer_exponents : rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_complex_integer_exponents : rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.conditions rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.body
    rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.result rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" + env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.body →
      env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.cosh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_cosh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_sinh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (-env "B"*env "b"*env "d"*env "e" - env "B"*env "b"*env "d"*env "f"*t) *
        hP + (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.conditions rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.body
    rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.result rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" + env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.cosh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_cosh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_sinh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (-env "B"*env "b"*env "d"*env "e" - env "B"*env "b"*env "d"*env "f"*t) *
        hP + (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.conditions rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.body
    rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.result rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.body →
      env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.sinh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_sinh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_cosh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.conditions rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.body
    rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.result rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.sinh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_sinh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_cosh _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #91: splitting into two integrals. -/
theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.conditions
      rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.result
      rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_eq_cosh_sub_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_eq_cosh_add_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_real : rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.9 #92: splitting into two integrals. -/
theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.conditions
      rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.result
      rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_eq_cosh_sub_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_eq_cosh_add_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_real : rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.9 #93: splitting into two integrals. -/
theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.conditions
      rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.result
      rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_eq_cosh_sub_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_eq_cosh_add_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_real : rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.9 #94: splitting into two integrals. -/
theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.conditions
      rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.result
      rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_eq_cosh_sub_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_eq_cosh_add_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_real : rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .real :=
  rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.x rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.conditions rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.body rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.result
      rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.integrals rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "c" "d" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.linear_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    (.pow (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide))))) (.var rfl) (by decide))

theorem rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution .real :=
  rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution .complex :=
  rubi06_07_09Rule082LinearPowerTimesPowerOfSinhOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.x rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.conditions rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.body rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.result
      rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.integrals rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "c" "d" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.linear_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    (.pow (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide))))) (.var rfl) (by decide))

theorem rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution .real :=
  rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution .complex :=
  rubi06_07_09Rule083LinearPowerTimesPowerOfCoshOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting_holds_complex_integer_exponents : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate) rfl []
    (by simp [rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting, rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate, Toolkit.expReduceWithConditionBNonzero] <;> tauto) (by simp)
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting_holds_real_integer_exponents : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate) rfl []
    (by simp [rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewriting, rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate, Toolkit.expReduceWithConditionBNonzero] <;> tauto) (by simp)
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy, rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy_holds_real_integer_exponents : rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy, rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule080LinearTimesLinearInSinhOverSquareOfLinearInSinhReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy, rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy_holds_real_integer_exponents : rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy, rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule081LinearTimesLinearInCoshOverSquareOfLinearInCoshReductionListCopyNondegenerate_holds_real_integer_exponents
