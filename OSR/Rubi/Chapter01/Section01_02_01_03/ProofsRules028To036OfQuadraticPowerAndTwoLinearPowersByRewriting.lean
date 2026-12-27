module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions
import OSR.Toolkit.WeightedRecurrence

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

variable [CharZero K]

end

section

open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate : CalculusRule := {rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm with
  id := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.id++"Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "e"*env "g"*(env "m"+env "p"+2))+(2*env "c"*((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0))) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+((-1)*env "b"*env "f"*env "g")+(env "a"*(env "g"^2)))*(env "m"+1))+(((2*env "c"*env "f")+((-1)*env "b"*env "g"))*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*z)+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Toolkit.zpow_succ_eq_mul (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((env "b"+(2*env "c"*t))) t := by
    convert (((((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul ((hasDerivAt_id' t)))))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Toolkit.hasDerivAt_zpow_succ du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm,rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq1 + ((env "f"+(env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq0

theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.Holds .real := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.Holds .complex := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_applies_somewhere_real_with_nonzero_integrand : Toolkit.RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting := by
  let sample : String → ℝ := fun s => if s="m" then -1 else if s="b" then 2 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]; constructor <;> positivity
  · projectNum [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_not_holds_real_with_any_added_conditions (extra : List Condition) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.conditions ++ extra,c.Holds FieldInterpretation.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" z) rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.body) :
    ¬ ({rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting with conditions := rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.conditions ++ extra} : CalculusRule).Holds .real := by
  apply not_reductionHolds_of_residual_integrand_undefined env t gs src
  refine ⟨rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.integrals[0], List.getElem_mem .., ?_⟩
  have gm := gs rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.conditions[1] (List.mem_append_left _ (List.getElem_mem ..))
  projectNum [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none] at gm
  obtain ⟨k,hk⟩ := gm
  have half : intValue? (env "m"+1/2)=none := by rw [(intValue?_eq_some_iff _ _).1 hk,Toolkit.intValue_intCast_add_half_eq_none]
  projectNum [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,half]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_not_holds_real_integer_exponents : ¬ rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_applies_somewhere_real_with_nonzero_integrand
  exact rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_not_holds_real_with_any_added_conditions [] env 1 (by simpa using gs) src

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

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate, rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨eq0, eq1, hnz⟩ := hcs
  obtain ⟨hs, ⟨hc, he⟩, -⟩ := hnz
  obtain ⟨hL, hQ⟩ := hF
  let D := c * e * (m + 2 * p + 3)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hs
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl ⟨⟨hc, he⟩, hs⟩⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_trinomial a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (g ^ 2)).mul h2).mul_const D⁻¹ using 1
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  linear_combination X * Y * eq1 + X * Y * (f + g * t) * eq0

theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm, rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm, rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm, rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm, rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Rule028LinearPowerTimesLinearSquaredTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, rfl, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have h5 := L.pow.ne_zero _ _ h3
  have e1 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by
    linear_combination -x * hq1 - x ^ 2 * hq2
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  rw [p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h2, p3.1⟩, by ring⟩

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

namespace OSR.Rubi

section

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.conditions rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.body rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.result
      rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -, -, hd, he, -, -, -, hc0⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hv := L.pow.ne_zero _ _ H1
  have hf : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination (-x) * hq
  have hl : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h
    by_cases hD : b ^ 2 - 4 * a * c = 0
    · have h1 : (c * d ^ 2 - a * e ^ 2) ^ 2 = 0 := by
        linear_combination d ^ 2 * e ^ 2 * hD + (c * d ^ 2 + a * e ^ 2 + b * d * e) * hq
      have h2 : c * d ^ 2 - a * e ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      have h3 : a * e + c * x * d = 0 := by
        field_simp at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero hc0 hd) hv (by linear_combination h2 + e * h3)
    · exact E.quadratic a b c x (hN.mono fun v hv => hv.2) hD (by rw [hf, h, mul_zero])
  have hQ : a + b * x + c * x ^ 2 ≠ 0 := hf ▸ mul_ne_zero hv hl
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k : 𝕜)) (r := (d + e * x) ^ k) k hv
    (by push_cast; ring) rfl
  have hp2 := L.pow_eq_of_zpow_eq (v := a * d⁻¹ + c * x * e⁻¹) (e := -1 * (k : 𝕜))
    (r := (a * d⁻¹ + c * x * e⁻¹) ^ (-k)) (-k) hl (by push_cast; ring) rfl
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * x + c * x ^ 2) (e := (k : 𝕜) + 1 * 2⁻¹)
    (r := I.root (a + b * x + c * x ^ 2) 2 *
      ((d + e * x) ^ k * (a * d⁻¹ + c * x * e⁻¹) ^ k)) k (L.root_pow _ _ H3 hQ)
    (by push_cast; ring) (by rw [← mul_zpow, ← hf])
  have hz : (a * d⁻¹ + c * x * e⁻¹) ^ (-k) * (a * d⁻¹ + c * x * e⁻¹) ^ k = 1 := by
    rw [← zpow_add₀ hl, neg_add_cancel, zpow_zero]
  refine ⟨by tauto, ?_⟩
  rw [hp1.2, hp2.2, hp3.2]
  linear_combination ((d + e * x) ^ k * P.pow (f + g * x) n * I.root (a + b * x + c * x ^ 2) 2) * hz

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_holds_real : rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_holds_complex : rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule036TwoLinearPowersTimesSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.complex .complex

end

end

end OSR.Rubi
