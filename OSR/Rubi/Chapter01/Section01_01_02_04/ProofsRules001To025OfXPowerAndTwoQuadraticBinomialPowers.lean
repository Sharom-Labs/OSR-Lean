module

public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ReductionFormula
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_04.RuleLemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

import OSR.Toolkit.QuarticPositive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨-, k, hk⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  refine ⟨⟨⟨by rw [hk']; exact K.defined_intCast_nhds_of_ne_zero hT2 k, K.defined_affine_nhds hA0⟩,
    K.defined_affine_nhds hC0⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, K.pow_two, zpow_add₀ hT, zpow_one, zpow_mul,
    zpow_two, pow_two]
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A, P.pow (c + d * P.pow t 2) q = C
  field_simp

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.body rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.result rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting,Defined,eval,hm,hp,i2,i3,i4] at hz
    normalise [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting,Defined,eval,hm,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting,Defined,eval,hm,hp,i2,i3,i4,factor,mul_zpow]
    ring

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.Holds .real := rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.Holds .complex := rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_real : Toolkit.ResultUndefinedWhereRuleApplies FieldInterpretation.real rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm :=  @rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies ℝ _ _ FieldInterpretation.real

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_real
  exact invalid (valid env guards t src).1.self_of_nhds

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_complex : Toolkit.ResultUndefinedWhereRuleApplies FieldInterpretation.complex rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm :=  @rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies ℂ _ _ FieldInterpretation.complex

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_complex
  exact invalid (valid env guards t src).1.self_of_nhds

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_real : Toolkit.ResultUndefinedWhereRuleApplies FieldInterpretation.real rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm :=  @rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies ℝ _ _ FieldInterpretation.real

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_real
  exact invalid (valid env guards t src).1.self_of_nhds

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_complex : Toolkit.ResultUndefinedWhereRuleApplies FieldInterpretation.complex rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm :=  @rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies ℂ _ _ FieldInterpretation.complex

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies_complex
  exact invalid (valid env guards t src).1.self_of_nhds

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

def rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate : CalculusRule := {rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm with
  id := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.id++"Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.conditions rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.body rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "b"*env "d"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.body) : jp<0 → u0 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jp (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jp (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Toolkit.zpow_succ_eq_mul (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Toolkit.hasDerivAt_zpow_succ du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jp+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (der0).mul (der1)
    simplifyExpr [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*t)+(2*env "p"*t)))*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

def rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate : CalculusRule := {rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm with
  id := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.id++"Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.conditions rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.body rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "a"*env "c"*env "e"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate])).2.2
    simpa [eval] using H
  have eq1 : (env "m"+(4*env "p")+5)=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.int (0))) (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Toolkit.zpow_succ_eq_mul (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Toolkit.hasDerivAt_zpow_succ du1 jp (ok1 t source.self_of_nhds)
  let u2 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok2 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body) : jp<0 → u2 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u2]
    tauto
  have step2 := Toolkit.zpow_succ_eq_mul (u2 t) jp (ok2 t source.self_of_nhds)
  have du2 : HasDerivAt u2 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der2 := Toolkit.hasDerivAt_zpow_succ du2 jp (ok2 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    have dom2 (lt : jp+1<0) : u2 z≠0 := ok2 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1,u2] at dom0 dom1 dom2
    tauto
  · have numDer := ((((hasDerivAt_const t ((-1):K))).mul (der0)).mul (der1)).mul (der2)
    simplifyExpr [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1,step2]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1,u2]
    linear_combination ((((-1)*env "a"*env "c"*env "e")+((-1)*env "b"*env "d"*env "e"*(t^4))+((-1 / 2 : K)*env "a"*env "d"*env "e"*(t^2))+((-1 / 2 : K)*env "b"*env "c"*env "e"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq1 + ((((-1 / 2 : K)*env "e"*(t^2))+((-1 / 2 : K)*env "e"*env "m"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

def rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate : CalculusRule := {rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm with
  id := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.id++"Nondegenerate"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0)), .ne (.var "m") (.int (-1))]++[.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)]}

omit [CharZero K] in
theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.conditions rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.body rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "a"*env "e"*(env "m"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "a"*env "d"*(env "m"+1))+((-1)*env "b"*env "c"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Toolkit.zpow_succ_eq_mul (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Toolkit.hasDerivAt_zpow_succ du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (((hasDerivAt_const t (env "c":K))).mul (der0)).mul (der1)
    simplifyExpr [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm,rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((-1)*env "e"*(t^2)))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*eq0

theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.Holds .real := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.Holds .complex := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate : CalculusRule := {rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.id ++ "Nondegenerate", conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))] ++ [Toolkit.bNonzeroOrMOneCondition]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.conditions rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.body rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.result rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.integrals rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval,assignmentWithSubstitutedIntegralValues]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    have good : env "b"≠0 ∨ j=0 := by
      have g := guards Toolkit.bNonzeroOrMOneCondition (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]); simp only [Condition.Holds,Defined,eval,true_and] at g
      rcases g with h|h
      · exact Or.inl (by simpa using h)
      · right
        have one : env "m"=1 := by simpa using h
        rw [val] at one
        have h1 : 2*j+1=1 := by exact_mod_cast one
        omega
    rcases hp : I.toInt? (env "p") with _|jp
    · have H := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hp] at H
    rcases hq : I.toInt? (env "q") with _|jq
    · have H := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hq] at H
    have plus : I.toInt? (env "p"+(env "m" + -1)*(2:K)⁻¹)=some (jp+j) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 half];push_cast;rfl)
    have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,hm,hp,hq,i2] at H
    have avoid : 2*j+1<0 → t≠0 := by tauto
    have nearP : ∀ᶠ u in 𝓝 (t^2), jp+j<0 → env "b"*u≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>env "b"*u) (by fun_prop)
      intro hj; by_cases h : jp<0
      · simp; tauto
      · have j0 : j<0 := by omega
        exact mul_ne_zero (good.resolve_right (by omega)) (pow_ne_zero _ (avoid (by omega)))
    have nearQ : ∀ᶠ u in 𝓝 (t^2), jq<0 → env "c"+env "d"*u≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>env "c"+env "d"*u) (by fun_prop)
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearP,nearQ] with u hu hv
      simplifyExpr [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,im,hp,hq,plus,half]
      simp at hu;tauto
    · rcases good with b0|rfl
      · simplifyExpr [Defined,eval,im,half,b0,zpow_ne_zero j b0]
      · simplifyExpr [Defined,eval,im,half]
    · simpa [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate,rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,eval,i2,im,hp,hq,plus,hm,half] using Toolkit.square_substitution_integrand_factor (env "b") t ((env "c"+env "d"*t^2)^jq) j jp good avoid

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.Holds .real := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.Holds .complex := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents _

/-- The extra guard is necessary even for pointwise definedness of the
original output; at m = 1 the interpreter allows the zero scale. -/
theorem Section01_01_02_04.b_ne_zero_or_m_eq_one_of_result_defined (I : FieldInterpretation K) (env : String → K) (guards : ∀ g∈rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.conditions, g.Holds I env)
    (ok : Defined I env rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.result) : env "b"≠0 ∨ env "m"=1 := by
  obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
  by_cases b0 : env "b"=0
  · right
    by_cases hj : j=0
    · simpa [hj] using val
    · have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
      simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,im,half,b0,zero_zpow _ hj] at ok
  · exact Or.inl b0

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq]
      ring

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #24: raising `m` by 4 and lowering `p` by 1. -/
theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.conditions
      rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.result
      rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t ^ 2) (p + (-1)) = P.pow (c + d * t ^ 2) p / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.1.3.4 #5: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.body rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.result
      rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, false_or] at *
  tauto

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.3.4 #8: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.body rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.result
      rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_quarters I, false_or] at *
  tauto

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.4 #40: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r28` with the condition `a ≠ 0`. -/
def rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #28: raising `m` by 4. -/
theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd3.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #43: raising `m` by 2. -/
theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions
      rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body
        rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result
      rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hk1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents
  .complex :=
  rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r42` with the condition `a ≠ 0`. -/
def rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
    id := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #42: raising `m` by 2. -/
theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions
      rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.result
      rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r26` with the condition `b ≠ 0`. -/
def rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #26: lowering `m` by 4 and raising `p` by 1. -/
theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + (-3)) = P.pow (e * t) m / (e * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (e * t) (m + (-4)) = P.pow (e * t) m / (e * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (e * t) (m + (-3)) = W3 at *
  generalize P.pow (e * t) (m + (-4)) = W4 at *
  generalize P.pow (a + b * t ^ 2) p = W5 at *
  generalize P.pow (c + d * t ^ 2) p = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #1: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.body
      rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.result rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ha, hc⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p ha hc (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨hX, (hA.and hC).mono fun x h => (hp x h.1 h.2).1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real : rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex : rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_mul_pow_of_opposite_linears

/-- #2: an elementary antiderivative for `x^3` when `b c + a d = 0`. -/
theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.body
      rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hrel, ⟨hb, hd⟩, hp⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).const_mul (4 * b * d * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * U * W * t) * hrel

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #3: an elementary antiderivative when `b c + a d = 0` and `m + 4 p + 5 = 0`. -/
theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.body
      rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hm, ⟨⟨ha, hc⟩, he⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).const_mul (-(4 * a * c * e * (p + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  obtain rfl : m = -(4 * p) - 5 := by linear_combination hm
  generalize P.pow (e * t) _ = X, P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * X * U * W * t ^ 2 * (p + 1)) * hrel

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #22: an elementary antiderivative when `a d (m + 1) = b c (m + 2 p + 3)`. -/
theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.conditions
      rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.body
      rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, he⟩, hm1⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X, P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * t ^ 2) * hrel

theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_real : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #19: the substitution `u = x^2`. -/
theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  refine ⟨⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul 2⁻¹ using 1
  · rfl
  field_simp

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #11: the substitution `u = x^2` for an odd `m`. -/
theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.conditions
      rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.body
      rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.result rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.integrals
        rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain rfl : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m - 1) * mul_inv_cancel₀ (two_ne_zero (α := 𝕜))
  rw [hk]
  simp only [K.pow_int] at *
  obtain ⟨⟨hX, hB⟩, hC⟩ := hF
  have hB0 := K.ne_zero _ _ hB.self_of_nhds
  have hb := left_ne_zero_of_mul hB0
  have ht : t ≠ 0 := fun h => hB0 (by simp [h])
  have hBk : P.powDefined (0 + b * t ^ 2) (p + k) := by
    simpa using K.shift_defined _ _ k hB.self_of_nhds
  have hBi : ∀ᶠ u in 𝓝 (t ^ 2), P.powDefined (b * u) (p + k) := by
    simpa using K.defined_affine_nhds hBk
  refine ⟨⟨hBi, K.defined_affine_nhds hC.self_of_nhds⟩, fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul (2 * b ^ k)⁻¹ using 1
  · rfl
  have hbk := zpow_ne_zero k hb
  rw [K.pow_add_int _ _ _ hB0, mul_zpow, zpow_add₀ ht, zpow_mul, zpow_one, zpow_ofNat]
  field_simp

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := p + 1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + 1 + -1) (r := P.pow (c + d
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * (-(b * c) / d) * c * e * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * e * (p + 1) = ((-4) * b * e * (p + 1)
        * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1))
        (hn1)) (pow_ne_zero _ H5)) (H6)
  have hn3 : 4 * (-(b * c) / d) * c * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * (p + 1) = ((-4) * b * (p + 1) * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1))
        (pow_ne_zero _ H5)) (H6)
  refine ⟨⟨⟨H7, hp2.1⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := p + -1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + -1 * 1) (r := P.pow (c + d * x ^ 2) p
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H8, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : -(b * c) / d + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : -(b * c) / d + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 4 * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (e * x) ((-1) * 2
      * p - 3) * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (e * x) ((-1)
      * 2 * p - 3)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * (((-1) * 2 * p - 3) + 1) ≠ 0 := by
    rw [show a * b * e * (((-1) * 2 * p - 3) + 1) = (-2) * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, H5⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm, rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_complex : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm, rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_real : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm, rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm, rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower OSR.FractionalPower.RealRule Filter Topology

/-- Use a logarithm of an absolute value in place of the printed inverse hyperbolic tangent. -/
def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "a")) (.var "d")) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3))) (.int (-1)))) (.app2 .add (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))))
  description := "Fourth-root antiderivative with a real logarithm of an absolute value" }

def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = d = 1`, `c = -2`, at `x = 2`. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [pr, p1, p3, p4, ar, ad, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqneg⟩, a0, b0, _, d0⟩ := hc
  have hqpos : 0 < -b ^ 2 * a⁻¹ := by simpa only [neg_mul] using neg_pos.2 hqneg
  simp only [neg_one_mul, one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = -b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]
    exact rpow_quarter hqpos
  generalize (-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = -b ^ 2 := by
    rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 3) (Or.inr rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) (hJ : c + d * v ^ 2 ≠ 0) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    fourth_root_negative_constant_slopes (W := W) (x := v) a0 H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne']) (fun z => mul_ne_zero b0 hJ (by rw [factor v H.2.1, z, mul_zero]))
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ htJ
  refine ⟨_, _, (ht.2.2.const_mul (b * (√2 * a * d * q ^ 3)⁻¹)), ?_, ?_⟩
  · rw [(fourth_root_square_cube htQ).2]
    change t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹ =
      b * (√2 * a * d * q ^ 3)⁻¹ *
        (√2 * q ^ 3 * a * t ^ 2 / (W t ^ 3 * (a + W t ^ 4)))
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := fun z => mul_ne_zero b0 htJ (by rw [factor t H.2.1, z, mul_zero])
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -t ^ 2 * hs
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hn := (slopes v hQ hJ).1
    have hd := right_ne_zero_of_mul hn
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (simp only [← sub_eq_add_neg];
         simpa only [W, neg_one_mul, ← sub_eq_add_neg, ne_eq, inv_eq_zero] using hd)
    · simp only [sub_eq_add_neg, neg_one_mul, W]

/-- Use a logarithm of an absolute value in place of the printed inverse hyperbolic tangent. -/
def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.var "d")) (.int (-1)))) (.app2 .add (.app1 .arctan (.app2 .mul (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2))))) (.int (-1)))))))))
  description := "Fourth-root antiderivative with a real logarithm of an absolute value" }

def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 1`. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [pr, p1, p3, p4, ar, ad, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ha, b0, _, d0⟩ := hc
  let A := a ^ (4⁻¹ : ℝ)
  have A0 : 0 < A := Real.rpow_pos_of_pos ha _
  have A4 : A ^ 4 = a := by rw [← Real.rpow_natCast]; exact rpow_quarter ha
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 1) (Or.inl rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (A ^ 4 + W v ^ 4) := by
    rw [A4]
    linear_combination he - d * hw
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := fourth_root_numerator_x_slopes A0 H.1
  refine ⟨_, _, (ht.2.comp t H.2.2).const_mul (-(√2 * A * d)⁻¹), ?_, ?_⟩
  · simp only [one_mul]
    change t * (W t * (c + d * t ^ 2))⁻¹ = -(√2 * A * d)⁻¹ *
      (-(2 * √2 * A * W t ^ 2) / (A ^ 4 + W t ^ 4) * (b * t / (2 * W t ^ 3)))
    have w0 : 0 < W t := H.1
    have y0 : A ^ 4 + W t ^ 4 ≠ 0 := by positivity
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize A ^ 4 + w ^ 4 = y at hs y0 ⊢
    field_simp [w0.ne', A0.ne', R0, d0, htJ, y0]
    linear_combination -t * hs
  · filter_upwards [hF'] with v ⟨hQ, _⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hn := (fourth_root_numerator_x_slopes A0 hW).1
    have hd := right_ne_zero_of_mul hn
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact Or.inr ha | exact Or.inr hQ | positivity |
        (simp only [neg_one_mul, ← sub_eq_add_neg];
         first | simpa only [ne_eq, inv_eq_zero] using hd | exact hn)

    · simp only [sub_eq_add_neg, neg_one_mul, A, W, Function.comp_apply]

/-- Use partial fractions with positive quadratic logarithm arguments. Unlike the
printed angular quotients, this form is regular at `x = 0`. -/
def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm : CalculusRule := { rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.int 1))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.int 4) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))))))))))
  description := "Fourth-root antiderivative with positive logarithm arguments, including at zero" }

def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.conditions rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.body rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  simp only [pr, p1, p3, p4, ar, ad, lr, ld, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqpos⟩, a0, b0, _, d0⟩ := hc
  have ha : 0 < a := inv_pos.mp (pos_of_mul_pos_right hqpos (sq_nonneg b))
  simp only [one_mul, neg_one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]; exact rpow_quarter hqpos
  generalize (b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = b ^ 2 := by rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 3) (Or.inr rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    quartic_positive_substitution_slopes (W := W) (x := v) ha H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne'])
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ
  refine ⟨_, _, (ht.2.2.2.const_mul (√2 * b * (q ^ 3 * a * d)⁻¹)), ?_, ?_⟩
  · rw [(fourth_root_square_cube htQ).2]
    change t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹ = _
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := by have w : 0 < W t := H.1; positivity
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -t ^ 2 * hs
  · filter_upwards [hF'] with v ⟨hQ, _⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have H := slopes v hQ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (first | exact H.1 | simpa only [W, neg_one_mul, ← sub_eq_add_neg] using H.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, one_mul, W]


end OSR.Rubi
