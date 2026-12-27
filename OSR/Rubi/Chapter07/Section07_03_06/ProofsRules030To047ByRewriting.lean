module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.IntegerPowerSteps
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_06.Lemmas
import OSR.Rubi.Chapter07.Section07_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_06.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionRules

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.conditions Toolkit.powerMOfLinearDE (Toolkit.exponentialOfNTimesArctanhOfCTimesExpression (Toolkit.linearExpression "a" "b"))
    (Toolkit.exponentialOfNTimesArctanhOfCTimesExpression (.var "a")) (by decide)
    (by simp [Toolkit.powerMOfLinearDE, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hb := hc (.eq (.var "b") (.int 0)) (by simp [rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  simp [Toolkit.exponentialOfNTimesArctanhOfCTimesExpression, Toolkit.linearExpression, Defined, eval, hb]

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_real_integer_exponents : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.Holds .real :=
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_complex_integer_exponents : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.Holds .complex :=
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_weightedRecurrenceStep (I : FieldInterpretation K) : WeightedRecurrenceStep I rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals[0].2 _root_.OSR.Toolkit.dPowerP := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Condition.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,_root_.OSR.Toolkit.dPowerP,assignmentWithUAndX,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + -(env "a"^2*x^2))/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := zpow_eq_mul_zpow_mul_inv_zpow _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real_integer_exponents : rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_weightedRecurrenceStep .real)

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex_integer_exponents : rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_weightedRecurrenceStep .complex)

end

section
open OSR OSR.Calculus Filter Topology

/-- Under any additional guards, a single admissible source neighbourhood
is enough to refute the real projection of this recurrence. -/
theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_not_holds_real_with_heads_integer_exponents (guards : List Condition) (env : String → ℝ) (t : ℝ)
    (hg : ∀ g ∈ guards, g.Holds .real env)
    (hs : ∀ᶠ x in 𝓝 t, Defined .real (Function.update env "x" x) rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.body) :
    ¬ ReductionHolds .real "x" guards rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.body rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.result rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.integrals := by
  apply not_reductionHolds_of_residual_integrand_undefined env t hg hs
  exact ⟨_,List.Mem.head _,Toolkit.arccoth_rewriting_integral_undefined_of_integrand_defined env t hs.self_of_nhds⟩

/-- counterexample: Every point in the real source domain is outside the domain of the residual artanh. Additional guards cannot yield an active real repair. -/
theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_not_holds_real_integer_exponents : ¬ rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.Holds .real := by
  let env : String → ℝ := fun s => if s="n" ∨ s="a" then 2 else 1
  apply rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_not_holds_real_with_heads_integer_exponents rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.conditions env 1
  · norm_num [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_neg_one,intValue?_eq_some_iff]
    exact ⟨1,by norm_num⟩
  · filter_upwards [lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)] with x hx
    have hz : 1 < 2*x := by linarith
    have hp : 0 < 2*x := by linarith
    have lo := inv_pos.mpr hp
    have hi : (2*x)⁻¹ < 1 := by rw [← one_div,div_lt_iff₀ hp]; linarith
    have bounds : 2*x ≠ 0 ∧ -1 < (2*x)⁻¹ ∧ (2*x)⁻¹ < 1 := ⟨hp.ne',by linarith,hi⟩
    simpa [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting,env,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_neg_one] using bounds

/-- With ordinary real powers the affine exponential factor is valid for
every real exponent on the real artanh domain. -/
theorem Section07_03_06.exp_mul_artanh_eq_rpow_div_rpow (z n : ℝ) (h : -1 < z ∧ z < 1) :
    Real.exp (n*Real.artanh z) = (1+z)^(n/2) / (1-z)^(n/2) := by
  have hp : 0 < 1+z := by linarith [h.1]
  have hm : 0 < 1-z := by linarith [h.2]
  rw [Real.artanh_eq_half_log ⟨h.1.le,h.2.le⟩, Real.log_div hp.ne' hm.ne',
    Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hm, ← Real.exp_sub]
  congr 1
  ring

end

section
open OSR OSR.Calculus Filter Topology

def Section07_03_06.sampleWithDMOneAndGivenN (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="d" ∨ s="m" then 1 else 0

end

section
open OSR OSR.Calculus

def rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate : CalculusRule := {rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy with
  id := "integration.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate"
  conditions := rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section07_03_06.rule43_weighted_step_real (r : CalculusRule) (hr : r = rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate) :
    WeightedRecurrenceStep FieldInterpretation.real r.conditions r.body r.integrals[0]!.2 (.int 1) := by
  intro env guards x u src
  have hg := guards (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
    (by subst r; exact List.Mem.head _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at hg
  obtain ⟨j,hj⟩ := hg
  have hz : -1 < env "c"*(env "a"+env "b"*x) ∧ env "c"*(env "a"+env "b"*x) < 1 := by
    subst r
    simp [rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy,
      Defined,eval,FieldInterpretation.real,assignmentWithUAndX] at src
    tauto
  obtain ⟨hp,hm,he⟩ := exp_mul_artanh_linear_of_even _ _ _ _ _ j ((intValue?_eq_some_iff ..).1 hj) hz
  have hmj := zpow_ne_zero j hm
  simp only [neg_mul, mul_assoc] at hp hm hmj he
  subst r
  simp [rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy,
      Defined,eval,FieldInterpretation.real,assignmentWithUAndX,Toolkit.intValue_real_neg_one,hj,hp,hm,hmj,he,mul_assoc] at src ⊢
  tauto

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.Holds .real :=
  rewriting_holds_of_weighted_recurrence (Section07_03_06.rule43_weighted_step_real _ rfl)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus

def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate : CalculusRule := {rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy with
  id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate"
  conditions := rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.conditions ++ [
    .ne Toolkit.oneMinusASquared (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    Toolkit.conditionPIsZeroOrCoefficientRelation]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_weightedRecurrenceStep_real : WeightedRecurrenceStep .real rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions
    rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.body rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.integrals[0]!.2 powerPOfCOverOneMinusASquared := by
  intro env gs x u src
  have he := gs rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions[1] (List.getElem_mem ..)
  have hq := gs rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions[3] (List.getElem_mem ..)
  have hg := gs rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions[4] (List.getElem_mem ..)
  have hd := gs rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions[5] (List.getElem_mem ..)
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,oneMinusASquared,conditionPIsZeroOrCoefficientRelation,Condition.Holds,Defined,eval,FieldInterpretation.real] at he hq hg hd
  obtain ⟨j,hj⟩ := hg
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,assignmentWithUAndX,Defined,eval,FieldInterpretation.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq_some_iff ..).1 hk
  have hN := (intValue?_eq_some_iff ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq_some_iff ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq_some_iff ..).2 (by rw [hP,hN];push_cast;ring)
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let Q := 1 + -(a^2); let P := c+d*x+e*x^2; let D := c*Q⁻¹
  let M := 1 + -a + -(b*x); let U := 1+a+b*x
  have qNZ : Q≠0 := hq
  have fac : k=0 ∨ P=D*M*U := by
    rcases hd with h|h
    · left; exact_mod_cast hP.symm.trans h
    · right
      change Q*d+2*a*b*c=0 at h
      change b^2*c+e*Q=0 at he
      change P=c*Q⁻¹*M*U
      field_simp [qNZ]
      dsimp [P,M,U]
      linear_combination x*h + x^2*he
  obtain ⟨hD,law⟩ := zpow_eq_mul_zpow_of_factorization P D M U k fac hkn
  have hm : M≠0 := by dsimp [M,a,b];linarith [hz.2]
  have hp : U≠0 := by dsimp [U,a,b];linarith [hz.1]
  have hU : 1+(a+b*x)=U := by dsimp [U];ring
  have hM : 1-(a+b*x)=M := by dsimp [M];ring
  have ex := even_exp_artanh hN hz.1 hz.2
  change Real.exp (env "n"*Real.artanh (a+b*x)) = _ at ex
  rw [hU,hM] at ex
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,oneMinusASquared,assignmentWithUAndX,Defined,eval,FieldInterpretation.real,
    hk,plus,minus,hq,show 1 + -env "a" + -(env "b"*x) ≠ 0 from hm,
    show 1+env "a"+env "b"*x ≠ 0 from hp]
  refine ⟨fun hk hc => hD hk (by simp [D,c,hc]),?_⟩
  change u*P^k*Real.exp (env "n"*Real.artanh (a+b*x))=D^k*(u*M^(k-j)*U^(k+j))
  rw [ex,law,zpow_add₀ hp,zpow_sub₀ hm,div_eq_mul_inv]
  ring

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_weightedRecurrenceStep_real

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section07_03_06.exists_int_eq_half_n_of_integral_defined (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.body)
    (hr : Defined .real (Function.update env "x" x) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,Defined,eval,FieldInterpretation.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq_some_iff ..).1 hj
  have hsum := (intValue?_eq_some_iff ..).1 hl
  push_cast
  linarith

theorem Section07_03_06.one_sub_a_sq_ne_zero_of_result_defined (env : String → ℝ)
    (hr : Defined .real env rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.result) : 1 + -(env "a" ^ 2) ≠ 0 := by
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,Defined,eval,FieldInterpretation.real] at hr
  exact hr.1

theorem Section07_03_06.exists_quadratic_power_exp_arctanh_integrand_ne_zero :
    ∃ env : String → ℝ, (∀ g ∈ rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.body) ∧
        eval .real (Function.update env "x" 0) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.body ≠ 0 := by
  refine ⟨Toolkit.sampleWithNTwoAndGivenD 0,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy,Toolkit.oneMinusASquared,Toolkit.conditionPIsZeroOrCoefficientRelation,Toolkit.sampleWithNTwoAndGivenD,Condition.Holds,Defined,eval,FieldInterpretation.real]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open Calculus

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.intValue_five _root_.OSR.Toolkit.intValue_six _root_.OSR.Toolkit.intValue_seven _root_.OSR.Toolkit.intValue_eight _root_.OSR.Toolkit.intValue_nine _root_.OSR.Toolkit.intValue_ten _root_.OSR.Toolkit.intValue_eleven _root_.OSR.Toolkit.intValue_twelve _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.6 #43: rewriting as another integral. -/
theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ae : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) q ∧ P.powDefined (1 + -u) q ∧
      I.exp (2 * q * I.fn .arctanh u) = P.pow (1 + u) q * (P.pow (1 + -u) q)⁻¹)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (cs : List Condition) :
    ReductionHoldsForAllExponents I P "x" cs
      rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.body rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.result
      rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.integrals := by
  intro env _ t hF
  simp [rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * (a + b * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * (a + b * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined UnaryOperation.arctanh (c * (a + b * x))) =>
    ae (c * (a + b * x)) (n * 2⁻¹) ha
  have he1 (x : 𝕜) : 1 + c * (a + b * x) = 1 + a * c + b * c * x := by ring
  have he2 (x : 𝕜) : 1 + -(c * (a + b * x)) = 1 + (-(a * c)) + (-(b * c * x)) := by ring
  simp only [he1, he2, show 2 * (n * 2⁻¹) = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹) = 0 ∨
      P.powDefined (P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹)) (-1) :=
    hq.mono fun x h => Or.inl (al.ne_zero _ _ h)
  have hr := (hae t hbb.self_of_nhds).2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_real : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    _root_.OSR.Rubi.Section07.ExpMulArtanhLaws.real.int InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real _

/-- Over `ℂ`, `Section07_03_06.exponentialExpression (2 q artanh u)` is the quotient of the principal powers of `1 + u` and `1 - u`,
because `artanh u` is half the difference of their logarithms. -/
theorem Section07_03_06.exp_two_mul_arctanh_eq_pow_div_pow (u q : ℂ) (h : FieldInterpretation.complex.fnDefined .arctanh u) :
    PowerExtension.complex.powDefined (1 + u) q ∧ PowerExtension.complex.powDefined (1 + -u) q ∧
      FieldInterpretation.complex.exp (2 * q * FieldInterpretation.complex.fn .arctanh u) =
        PowerExtension.complex.pow (1 + u) q * (PowerExtension.complex.pow (1 + -u) q)⁻¹ := by
  have h1 : 1 + u ∈ Complex.slitPlane := h.1
  have h2 : 1 + -u ∈ Complex.slitPlane := by rw [← sub_eq_add_neg]; exact h.2
  refine ⟨Or.inl h1, Or.inl h2, ?_⟩
  rw [(InverseFunctionValueLaws.complex.arctanh_ln u h).2.2]
  show Complex.exp (2 * q * (2⁻¹ * Complex.log (1 + u) + -(2⁻¹ * Complex.log (1 + -u)))) =
    (1 + u) ^ q * ((1 + -u) ^ q)⁻¹
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2), ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  ring

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting_holds_real : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting.HoldsForAllExponents .real :=
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    _root_.OSR.Rubi.Section07.ExpMulArtanhLaws.real.int InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real _

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting_holds_complex : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section07_03_06.exp_two_mul_arctanh_eq_pow_div_pow InverseFunctionDerivativeLaws.complex PowerAlgebraLaws.complex _

omit [CharZero 𝕜] in
/-- 7.3.6 #43: rewriting as another integral. -/
theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.conditions
      rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.body rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.result
      rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase, Toolkit.exponentialOfNTimesArctanhOfCTimesExpression, Toolkit.powerMOfLinearDE,
    Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hb00 : b = 0 := by tauto
  simp only [hb00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbc := hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb h1
  have hex0 := fc.exp_ne (n * I.fn UnaryOperation.arctanh (c * a))
  generalize I.exp (n * I.fn UnaryOperation.arctanh (c * a)) = ex1 at *
  generalize I.fn UnaryOperation.arctanh (c * a) = z1 at *
  generalize P.pow (d + e * t) m = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_real : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.HoldsForAllExponents .real :=
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_complex : rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Release 7.3.6 #44 fails at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_not_holds_real : ¬rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  by
  intro h
  let env : String → ℝ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℝ) (hu : u ≠ 0) : PowerExtension.real.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExtension.real.pow 0 2 = 0 := by rw [PowerDerivativeLaws.real.pow_two]; simp
  have hcs : ∀ c ∈ rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, Toolkit.oneMinusASquared, Toolkit.conditionPIsZeroOrCoefficientRelation,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : FieldInterpretation.real.fnDefined .arctanh 0 := by simp [FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update env "x" 1) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, assignmentWithIntegralValues, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

/-- Release 7.3.6 #44 fails over `ℂ` at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate_not_holds_off_all_cuts : ¬rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.HoldsOffAllCuts
  .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℂ) (hu : u ≠ 0) : PowerExtension.complex.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExtension.complex.pow 0 2 = 0 := by rw [PowerDerivativeLaws.complex.pow_two]; simp
  have hcs : ∀ c ∈ rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, Toolkit.oneMinusASquared, Toolkit.conditionPIsZeroOrCoefficientRelation,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : FieldInterpretation.complex.fnDefined .arctanh 0 := by simp [FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" 1) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingNondegenerate, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCopy, DefinedWithPowers, evalWithPowers, env, assignmentWithIntegralValues, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = variableM, env "c" = variableC, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : variableC + d * x ^ 2 = variableC * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : variableC ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1⟩, p2.1, ?_⟩
  have h7 : variableC ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = variableM, env "c" = variableC, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : variableC + d * x ^ 2 = variableC * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : variableC ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : variableC ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.conditions rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.body rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.result rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "n" = n, env "c" = variableC, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have ha1 : (a * variableC⁻¹ + b * x * variableC⁻¹)⁻¹ = variableC * (a + b * x)⁻¹ := by field_simp
  simp only [ha1]
  have hn1 : a * variableC⁻¹ + b * x * variableC⁻¹ ≠ 0 := by
    rw [show a * variableC⁻¹ + b * x * variableC⁻¹ = ((a + b * x)) / (variableC) by (field_simp)]
    exact div_ne_zero (H5) (H3)
  exact ⟨⟨⟨⟨H3, H3⟩, hn1⟩, H6⟩, trivial⟩

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_real : rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.HoldsForAllExponents .real := rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_off_all_cuts : rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_complex : rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting_holds_off_all_cuts

end

end OSR.Rubi
