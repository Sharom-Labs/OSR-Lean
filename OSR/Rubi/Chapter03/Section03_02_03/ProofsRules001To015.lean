module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter03.Section03_02.Lemmas
public import OSR.Rubi.Chapter03.Section03_02_03.RuleLemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "C", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .ne (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 19326
  description := "RUBI 3.2.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.body (rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,hn] at ht
  have g0 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0
  have g1 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[1]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g1
  have g2 := hc _ (show rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate.conditions by simp [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate])
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at g2
  let U := fun w:ℝ => env "d"+env "e"*w
  let V := fun w:ℝ => env "f"+env "g"*w
  let R := Real.sqrt (U t)
  let S := Real.sqrt (V t)
  have ht := hF.self_of_nhds
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, hn] at ht
  have rv : S≠0 := by tauto
  have arg : 0 < env "c"*R*S⁻¹ := by tauto
  have ru : R≠0 := by intro hh; simp [hh] at arg
  have up : 0<U t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ru))
  have vp : 0<V t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm rv))
  have R2 : R^2=U t := Real.sq_sqrt up.le
  have S2 : S^2=V t := Real.sq_sqrt vp.le
  have den : env "A"+env "B"*t+env "C"*t^2≠0 := by tauto
  have dg : HasDerivAt (fun w => Real.sqrt (U w)*(Real.sqrt (V w))⁻¹)
      (((env "e"/(2*R))*S-R*(env "g"/(2*S)))/S^2) t := by
    have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).sqrt up.ne'
    have dV := (((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")).sqrt vp.ne'
    apply (dU.div dV rv).congr_deriv
    simp [R,S,U,V]
  have nearU : ∀ᶠ w in 𝓝 t, 0≤U w ∧ 0≤V w ∧ Real.sqrt (V w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,hn] at hw
    tauto
  have cA : ContinuousAt (fun u:ℝ => env "c"*u) (R*S⁻¹) := continuousAt_const.mul continuousAt_id
  have harg : 0<env "c"*(R*S⁻¹) := by rwa [←mul_assoc]
  have nearLog : ∀ᶠ u in 𝓝 (R*S⁻¹), 0<env "c"*u :=
    cA.tendsto.eventually (lt_mem_nhds harg)
  have nearI := eventually_ne_nhds (mul_ne_zero ru (inv_ne_zero rv))
  have hlog : kn<0 → env "a"+env "b"*Real.log (env "c"*(R*S⁻¹))≠0 := by rw [←mul_assoc]; tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (R*S⁻¹), env "a"+env "b"*Real.log (env "c"*u)≠0 := fun h =>
    (continuousAt_const.add (continuousAt_const.mul ((Real.continuousAt_log harg.ne').comp cA))).eventually_ne (hlog h)
  rn [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,leftFactorOrSelf,hn]
  refine ⟨g2,⟨nearU.mono (fun _ hw => hw.1),nearU.mono (fun _ hw => hw.2.1),nearU.mono (fun _ hw => hw.2.2)⟩,
    ⟨⟨nearLog,nearV⟩,nearI⟩,_,dg,?_⟩
  let T := env "A"+env "B"*t+env "C"*t^2
  let K := env "e"*env "f"+ -(env "d"*env "g")
  have knz : K≠0 := g2.2
  have tnz : T≠0 := den
  have eqD : R^2*S^2*env "C" = T*env "e"*env "g" := by
    rw [R2,S2]; dsimp [U,V,T]; linear_combination g0 - t*g1
  have diff : env "e"*S^2-env "g"*R^2=K := by rw [R2,S2]; dsimp [U,V,K]; ring
  have slp : ((env "e"/(2*R)*S-R*(env "g"/(2*S)))/S^2) = K/(2*R*S^3) := by
    rw [←diff]; field_simp [ru,rv]
  change (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn*T⁻¹ =
    2*env "e"*env "g"*(K⁻¹*(env "C")⁻¹)*((env "a"+env "b"*Real.log (env "c"*(R*S⁻¹)))^kn*(S*R⁻¹))*_
  rw [slp,←mul_assoc (env "c") R S⁻¹]
  generalize (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn=P
  field_simp [knz,tnz,ru,rv,g2.1]
  linear_combination P*eqD

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="f" ∨ s="h" ∨ s="p" ∨ s="q" ∨ s="r" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r), when h (m + 1) ≠ 0 and p, q, r ≠ 0 -/
def rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9163
  description := "∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r), when h (m + 1) ≠ 0 and p, q, r ≠ 0"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:4" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#4"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate rfl rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate] at hi
    rcases hi with rfl | rfl <;> rfl

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The extra p=0 branch admits d=0 and a nonzero integrand on the whole line. -/
theorem Section03_02_03.rule001_applies_with_d_eq_zero (I : FieldInterpretation K) (logone : I.lnDefined 1) :
    ∃ (env : String → K) (t : K), (∀ g∈rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions,g.Holds I env) ∧
      env "d"=0 ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body) ∧
      eval I (Function.update env "x" t) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body≠0 := by
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have zero : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  refine ⟨Toolkit.sampleWithBDSZeroAndGivenP 0,0,?_,by simp [Toolkit.sampleWithBDSZeroAndGivenP],?_,?_⟩
  · simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting,Condition.Holds,Defined,eval,Toolkit.sampleWithBDSZeroAndGivenP,zero]
  · filter_upwards with z
    simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,
      rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, Defined, eval,
      Toolkit.linearCPlusDTimesX, Toolkit.sampleWithBDSZeroAndGivenP, one, zero, logone]
  · simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting,eval,Toolkit.sampleWithBDSZeroAndGivenP,zero]

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

/-- The wildcard u accepts an arbitrary pointwise weight. -/
theorem Section03_02_03.proportional_logarithm_weighted_step (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.integrals[0].2 (.int 1) := by
  intro env guards z weight source
  let E := assignmentWithUAndX env z weight
  have base : Defined I E fTimesProductOfLinearPowersPAndQ := source.2.1.1.2.1
  obtain ⟨dom,eq⟩ := linear_powers_product_eq_proportional_linear_power I env z weight guards base
  change Defined I E (uTimesPowerOfLogarithmOfETimesPower fTimesProductOfLinearPowersPAndQ) at source
  change True ∧ Defined I E (uTimesPowerOfLogarithmOfETimesPower fTimesProportionalLinearPowerPPlusQ) ∧ eval I E (uTimesPowerOfLogarithmOfETimesPower fTimesProductOfLinearPowersPAndQ)=eval I env (.int 1)*eval I E (uTimesPowerOfLogarithmOfETimesPower fTimesProportionalLinearPowerPPlusQ)
  have wrap (a : Expr) : Defined I E (uTimesPowerOfLogarithmOfETimesPower a) ↔ Defined I E a ∧
      (∃ j, I.toInt? (E "r")=some j ∧ (j<0 → eval I E a≠0)) ∧
      I.lnDefined (E "e"*eval I E (.pow a (variableExpression "r"))) ∧
      ∃ j, I.toInt? (E "s")=some j ∧ (j<0 → I.ln (E "e"*eval I E (.pow a (variableExpression "r")))≠0) := by
    simp [Defined,eval,and_assoc]
  have valpow : eval I E (powerExpression fTimesProductOfLinearPowersPAndQ (variableExpression "r")) = eval I E (powerExpression fTimesProportionalLinearPowerPPlusQ (variableExpression "r")) := by
    change (match I.toInt? (E "r") with | some n => eval I E fTimesProductOfLinearPowersPAndQ^n | none => 0) = _
    rw [show eval I E fTimesProductOfLinearPowersPAndQ = eval I E fTimesProportionalLinearPowerPPlusQ from eq]
    rfl
  refine ⟨trivial,(wrap _).2 ?_,?_⟩
  · have facts := (wrap _).1 source
    rw [← valpow, ← show eval I E fTimesProductOfLinearPowersPAndQ=eval I E fTimesProportionalLinearPowerPPlusQ from eq]
    exact ⟨dom,facts.2⟩
  · have ext (a b : Expr) (h : eval I E a = eval I E b) :
        eval I E (uTimesPowerOfLogarithmOfETimesPower a)=eval I E (uTimesPowerOfLogarithmOfETimesPower b) := by
      simp only [eval,h]
    simpa [eval] using ext fTimesProductOfLinearPowersPAndQ fTimesProportionalLinearPowerPPlusQ eq

/-- `rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate`, stated through its shared definition. -/
def rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate : CalculusRule := { rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy with id := "integration.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate" }

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate.Holds .real := by
  show rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section03_02_03.proportional_logarithm_weighted_step _)

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate.Holds .complex := by
  show rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.Holds .complex
  exact rewriting_holds_of_weighted_recurrence (Section03_02_03.proportional_logarithm_weighted_step _)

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section03_02_03.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0] -/
def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.var "m")) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "s", "t", "m", "n", "p", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0), .int (.var "m"), .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9251
  description := "rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0]"
  provenance := Section03_02_03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `d/dw log (e (f Aᵖ C^q)^r) = r (p b/A + q d/C)` for linear `A`, `C`, where the
argument is positive and `p, q, r ≠ 0`. -/
theorem Section03_02_03.hasDerivAt_log_nested_linear_powers (e f a b c d : ℝ) (p q r : ℤ) (t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (h : 0 < e * (f * (a + b * t) ^ p * (c + d * t) ^ q) ^ r) :
    a + b * t ≠ 0 ∧ c + d * t ≠ 0 ∧
    HasDerivAt (fun w => Real.log (e * (f * (a + b * w) ^ p * (c + d * w) ^ q) ^ r))
      ((r : ℝ) * ((p : ℝ) * b * (a + b * t)⁻¹ + (q : ℝ) * d * (c + d * t)⁻¹)) t := by
  have hA : a + b * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow p hp, mul_zero, zero_mul, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hC : c + d * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow q hq, mul_zero, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hP : f * (a + b * t) ^ p * (c + d * t) ^ q ≠ 0 := by
    intro h0
    rw [h0, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have he : e ≠ 0 := by rintro rfl; simp at h
  have hf : f ≠ 0 := by rintro rfl; simp at hP
  refine ⟨hA, hC, ?_⟩
  have hAd : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hCd : HasDerivAt (fun w => c + d * w) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have hAp := (hasDerivAt_zpow p _ (Or.inl hA)).comp t hAd
  have hCp := (hasDerivAt_zpow q _ (Or.inl hC)).comp t hCd
  have hPd := (hAp.const_mul f).mul hCp
  have hPr := (hasDerivAt_zpow r _ (Or.inl hP)).comp t hPd
  have hg := (hPr.const_mul e).log h.ne'
  convert hg using 1
  all_goals first
    | (funext w; simp [Function.comp_def]; done)
    | (simp only [Function.comp_def, Pi.mul_apply]
       rw [zpow_sub_one₀ hA, zpow_sub_one₀ hC, zpow_sub_one₀ hP]
       have hAp0 := zpow_ne_zero p hA
       have hCq0 := zpow_ne_zero q hC
       have hPr0 := zpow_ne_zero r hP
       generalize a + b * t = A at *
       generalize c + d * t = C at *
       field_simp
       try ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.conditions rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals
  intro env hc x0 hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hq0 : env "q" ≠ 0 := by have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hk0 : env "k" ≠ 0 := by intro h; simp [h] at hA0
  have hn0 : env "n" ≠ 0 := by intro h; simp [h] at hA0
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, hk_q, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  have g_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  have hkm : 0 < km := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_m; simp only [h_m] at g_m
    exact ord _ _ (by simpa using g_m)
  have hkn0 : kn ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hkp0 : kp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hq0; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hm0 : ¬ km < 0 := by omega
  have hm1' : ¬ km + 1 < 0 := by omega
  have hGne : ∀ w : ℝ, 0 < env "i" * (env "g" + env "h" * w) ^ kn → (env "g" + env "h" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kn hkn0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body →
      0 < env "i" * (env "g" + env "h" * w) ^ kn ∧ 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) ∧ (env "j" + env "k" * w) ≠ 0 := by
    intro w h
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm0] at h
    first | exact ⟨h.1.1.2, h.1.2.2, h.2⟩ | exact ⟨h.1.1.1.2, h.1.2.2, h.2⟩ | tauto
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2, h3⟩ := hBody w hw
      obtain ⟨hA, hC, hf⟩ := hfac w h2
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, hA, hC, hGne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    obtain ⟨hA, hC, hf⟩ := hfac w h2
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, h2, hA, hC, hf, hA0, zpow_ne_zero kp hA, zpow_ne_zero kq hC, hGne w h1]
  · simp only [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hpos1, hpos2, hJ0⟩ := hBody x0 hF.self_of_nhds
    have hG0 := hGne x0 hpos1
    obtain ⟨hA0', hC0', hL2⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr x0 hkp0 hkq0 hkr0 hpos2
    have hh0 : env "h" ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hG0
      apply hG0
      have : env "g" * env "k" = 0 := by rw [h0] at heq; linear_combination -heq
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hk0
    have hJe : (env "j" + env "k" * x0) = env "k" * (env "g" + env "h" * x0) * (env "h")⁻¹ := by
      field_simp
      first | linear_combination heq | linear_combination -heq | linear_combination (-1) * heq
    have hJinv : (env "j" + env "k" * x0)⁻¹ = env "h" * (env "k" * (env "g" + env "h" * x0))⁻¹ := by
      rw [hJe, mul_inv, inv_inv]; ring
    have hΦ1' : HasDerivAt (Φ "I1") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "a" + env "b" * x0)⁻¹) x0 := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "c" + env "d" * x0)⁻¹) x0 := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" x0) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body = (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km * Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) * (env "j" + env "k" * x0)⁻¹ := by
      simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result) =
        fun w => (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * w) ^ kn)) ^ (km + 1) * Real.log (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ +
          -1 * env "b" * env "p" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I1" w +
          -1 * env "d" * env "q" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF, hJinv]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") x0 := by
      simpa using ((hasDerivAt_id' x0).const_mul (env "h")).const_add (env "g")
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "i") (env "g" + env "h" * x0) kn hpos1).comp x0 hGd
    have hM := (hL1.const_mul (env "t")).const_add (env "s")
    have hMp := HasDerivAt.comp x0 (hasDerivAt_zpow (km + 1) _ (Or.inr (by omega))) hM
    refine ((((hMp.mul hL2).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), div_eq_mul_inv]
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km = Mk
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) = Mv
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) = L
    generalize hAe : env "a" + env "b" * x0 = A at hA0' ⊢
    generalize hCe : env "c" + env "d" * x0 = C at hC0' ⊢
    generalize hGe : (env "g" + env "h" * x0) = Gv at hG0 ⊢
    simp only [h_m, h_n, h_p, h_q, h_r] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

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
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

/-- ∫ log(e (f (a + b x)^p (c + d x)^q)^r)^s, when b ≠ 0 and p, q, r ≠ 0 -/
def rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "r")) (.var "s")) (.app2 .add (.var "p") (.var "q"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "s")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))), ("I2", .app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.app2 .add (.var "p") (.var "q")) (.int 0), .int (.var "s"), .gt (.var "s") (.int 0), .gt (.int 4) (.var "s"),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9162
  description := "∫ log(e (f (a + b x)^p (c + d x)^q)^r)^s, when b ≠ 0 and p, q, r ≠ 0"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#2"

/-- ∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0 -/
def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "s"), .gt (.var "s") (.int 0), .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9164
  description := "∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#7"

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.conditions rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.result rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hN_b : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_s : intValue? (env "s") with _ | ks
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s] at h
  have h_s : env "s" = (ks : ℝ) := (intValue?_eq_some_iff _ _).1 hk_s
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  have hg_s := hc (.gt (.var "s") (.int 0)) (by simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate])
  have hkspos : 0 < ks := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_s
    rw [h_s] at hg_s
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((ks : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_s
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have e1 : intValue? (env "s" + -1 * 1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have e1' : intValue? (env "s" + -1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have hks0 : ¬ ks < 0 := by omega
  have hks1 : ¬ ks - 1 < 0 := by omega
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      simp [Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', hks1, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_s, hks0, hA, hC, hf, hpw, hN_b, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
  · simp only [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    obtain ⟨hA, hC, hL⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks := by
      simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_s, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.result) =
        fun w => (((((env "a" + (env "b" * w)) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr) ^ ks) * (env "b")⁻¹) + (((((-1) * env "r") * env "s") * (env "p" + env "q")) * Φ "I1" w)) + (((((env "q" * env "r") * env "s") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_s, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hLs := HasDerivAt.comp t (hasDerivAt_zpow ks _ (Or.inr (by omega))) hL
    refine ((((hAd.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hk' : (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    simp only [h_p, h_q, h_r, h_s] at *
    generalize (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) = Lk
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

theorem rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.conditions rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.result rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_W := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hN_W
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h

  have e2 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hGb : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body → (km < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero] at h
    first | exact h.1 | exact h.1.1 | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      have hg := hGb w hw
      have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
      simp [Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
      first | done | exact hg' | tauto
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    have hg := hGb w hw
    have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
    simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, e2, hA, hC, hf, hpw, hN_W, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
    first | done | exact hg' | tauto
  · simp only [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    have hG0' := hGb t hF.self_of_nhds
    have hG0 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km := by
      by_cases h : km < 0
      · exact Or.inl (hG0' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨hA, hC, hL⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ (km + 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" + env "h" * t) ^ (km + 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.body = (env "g" + env "h" * t) ^ km * Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) := by
      simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate.result) =
        fun w => (((((env "g" + (env "h" * w)) ^ (km + 1) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr)) * (env "h" * (env "m" + 1))⁻¹) + ((((((-1) * env "b") * env "p") * env "r") * (env "h" * (env "m" + 1))⁻¹) * Φ "I1" w)) + ((((((-1) * env "d") * env "q") * env "r") * (env "h" * (env "m" + 1))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_02_03Rule004LinearPowerTimesLogOfPowerOfTwoLinearPowersReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, e2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "h")).const_add (env "g")
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (km + 1) _ hG1) hGd
    have hLs := hL
    refine ((((hGp.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hG0]
    simp only [h_p, h_q, h_r, h_m] at *
    try casesm* _ ∧ _
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize (env "g" + env "h" * t) ^ km = Gk
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.conditions rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.result rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.integrals
  intro env hc t hF
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_W := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hN_W
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_s : intValue? (env "s") with _ | ks
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s] at h
  have h_s : env "s" = (ks : ℝ) := (intValue?_eq_some_iff _ _).1 hk_s
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  have hg_s := hc (.gt (.var "s") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate])
  have hkspos : 0 < ks := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_s
    rw [h_s] at hg_s
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((ks : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_s
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have e1 : intValue? (env "s" + -1 * 1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have e1' : intValue? (env "s" + -1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have hks0 : ¬ ks < 0 := by omega
  have hks1 : ¬ ks - 1 < 0 := by omega
  have e2 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hGb : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body → (km < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1 | exact h.1.1 | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      have hg := hGb w hw
      have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
      simp [Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
      first | done | exact hg' | tauto
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    have hg := hGb w hw
    have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, hN_W, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
    first | done | exact hg' | tauto
  · simp only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    have hG0' := hGb t hF.self_of_nhds
    have hG0 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km := by
      by_cases h : km < 0
      · exact Or.inl (hG0' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨hA, hC, hL⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body = (env "g" + env "h" * t) ^ km * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks := by
      simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.result) =
        fun w => (((((env "g" + (env "h" * w)) ^ (km + 1) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr) ^ ks) * (env "h" * (env "m" + 1))⁻¹) + (((((((-1) * env "b") * env "p") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I1" w)) + (((((((-1) * env "d") * env "q") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "h")).const_add (env "g")
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (km + 1) _ hG1) hGd
    have hLs := HasDerivAt.comp t (hasDerivAt_zpow ks _ (Or.inr (by omega))) hL
    refine ((((hGp.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hk' : (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    rw [Toolkit.real_zpow_succ_of _ _ hG0]
    simp only [h_p, h_q, h_r, h_m, h_s] at *
    try casesm* _ ∧ _
    generalize (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) = Lk
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize (env "g" + env "h" * t) ^ km = Gk
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.3 #10: rewriting as the same integral. -/
theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.conditions
      rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.body rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.result
      rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_real : rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_complex : rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi03_02_03Rule011PowerOfLinearInLogOfLinearPowerTimesExpOfFunctionOverLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.3 #8: splitting into two integrals. -/
theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.conditions
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, hn6, hn7, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (hasDerivAt_fun_comp (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_real : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_complex_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_real_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents

