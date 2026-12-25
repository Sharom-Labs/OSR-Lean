module

public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.body
      rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  refine ⟨⟨by rw [hk']; exact K.defined_intCast_nhds_of_ne_zero hT2 k, K.defined_affine_nhds hA0⟩, fun Φ h1 => ?_⟩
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
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A
  field_simp

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule := {rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm with
  id := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.id++"Nondegenerate"
  conditions := [.ne (.var "p") (.int (-1))]++[.ne (.var "b") (.int 0)]}

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K] (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm])).2.2
    simpa [eval] using H
  have pm : env "p"≠ -1 := by
    have H := (guards (.ne (.var "p") (.int (-1))) (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm])).2.2
    simpa [eval] using H
  have m1 : env "p"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "p") with _|k
  · have H := source.self_of_nhds
    simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "p"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z^2
  let D := (2:K)*env "b"*(env "p"+1)
  have dn : D≠0 := mul_ne_zero (mul_ne_zero (by norm_num) b0) m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.body) : k<0 → U z≠0 := by
    simpa [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm,Defined,eval,hk,U,i2] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm,Defined,eval,im,k1,b0,m1,i2]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b"*(2*t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a") using 1
      norm_num
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du)).mul_const D⁻¹
    simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm,eval,k1,im,hk,i2,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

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

def rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule := {rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm with
  id := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.id++"Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0)), .ne (.var "m") (.int (-1))]++[.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.int 0)]}

omit [CharZero K] in
theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "a"*env "c"*(env "m"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int (1)))) (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : (env "m"+(2*env "p")+3)=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "c"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "c") t := by
    convert (((hasDerivAt_const t (env "c":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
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
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (der0).mul (der1)
    simplifyExpr [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination ((env "b"*env "c"*(t^2)))*((env "c"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*eq0

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.Holds .real := rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.Holds .complex := rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp62Cx27.rubi1132r44_counterexample_complex). -/
theorem rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting_not_holds_complex_integer_exponents : ¬ rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.body rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.result rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" then (-2 : ℂ) else if s = "b" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined DerivativeLaws.complex "x" (fun s => if s = "a" then (-2 : ℂ) else if s = "b" then (3 : ℂ) else 0) (1 : ℂ) rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.body (by simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, IsDifferentiable, DerivativeLaws.complex, Defined, eval, Expr.varList, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, cx_sin_12, cx_cos_12, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, cx_sin_12, cx_cos_12, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Condition.Holds, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, cx_sin_12, cx_cos_12, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complex_sqrt_eq_zero, Toolkit.complex_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.complex_sqrt_two_eq_ofReal_sqrt_two, Toolkit.complex_sqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complex_sqrt_three, Toolkit.complex_sqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complex_sqrt_four, Toolkit.complex_sqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complex_sqrt_five, Toolkit.complex_sqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complex_sqrt_six, Toolkit.complex_sqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complex_sqrt_seven, Toolkit.complex_sqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complex_sqrt_eight, Toolkit.complex_sqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complex_sqrt_nine, Toolkit.complex_sqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complex_sqrt_ten, Toolkit.complex_sqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complex_sqrt_eleven, Toolkit.complex_sqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complex_sqrt_twelve, Toolkit.complex_sqrt_inv_twelve, cx_sin_12, cx_cos_12, ComplexFunctions.sec, ComplexFunctions.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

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

/-- counterexample: at a = -2, b = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined at x = 1 (Lean theorem rubi1132r44_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting_not_holds_real_integer_exponents : ¬ rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.body rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.result rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" then (-2 : ℝ) else if s = "b" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Condition.Holds, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [RealFunctions.csc, RealFunctions.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq_some_iff _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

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
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.2 #6: rewriting as the same integral. -/
theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.3.2 #41: raising `4⁻¹` by 1. -/
theorem rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.conditions
      rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.result
      rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, Toolkit.not_exists_toInt_one_quarter I, Toolkit.not_exists_toInt_five_quarters I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (5 * 4⁻¹) hbc hbc (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬I.root (c * x) 2 = 0) ∧ ¬P.pow (a + b * x ^ 2) 4⁻¹ = 0 ∨
    P.powDefined (c * I.root (c * x) 2 * P.pow (a + b * x ^ 2) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcw := al.ne_zero _ _ hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * v) (ic.root _ hba.self_of_nhds hbb0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_inv (by grind)).const_mul
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize I.root (c * t) 2 = z1 at *
  have hbb_c : c ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz3
  grind

theorem rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex InverseFunctionDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1122r8` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #8: raising `p` by 1. -/
theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1122r7` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #7: raising `m` by 2. -/
theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy _root_.OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm _root_.OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #2: the power rule for `x (a + b x^2)^p`. -/
theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.body
      rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hb⟩ := hcs
  have h2 : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨⟨hFi, Or.inl ⟨hb, h2⟩⟩, ?_⟩
  refine ((Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.2 #3: the integral has one term when `m + 2 p + 3 = 0`. -/
theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body
      rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hmp, -, ⟨ha, hc⟩, hm⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hXi, hAi⟩, Or.inl ⟨⟨ha, hc⟩, hm⟩⟩, ?_⟩
  refine (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one m hX0]
  have key : (m + 1) * (a + b * t ^ 2) + (p + 1) * (b * (2 * t)) * t = a * (m + 1) := by
    linear_combination b * t ^ 2 * hmp
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c * t) m = X
  trans X * U * ((m + 1) * (a + b * t ^ 2) + (p + 1) * (b * (2 * t)) * t) / (a * (m + 1))
  · generalize a + b * t ^ 2 = z at hA0 ⊢
    field_simp
  · rw [key]
    field_simp

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.body rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.result rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * (c * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (((k1 : 𝕜) - 3) * P.pow (a + b * x ^ 2) (5 * 4⁻¹) * b) / ((a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) = ((k1 : 𝕜) - 3) * b by (field_simp; ring)]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp5.1, Or.inr H6, H7⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination c * h)
  have hn5 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.body rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.result rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c * x) ((k1 : 𝕜) / 2)
      * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow (c * x) ((k1 : 𝕜) / 2)
      * (c * x) ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : a * c * ((k1 : 𝕜) / 2 + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show a * c * ((k1 : 𝕜) / 2 + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * a * c * ((k1 : 𝕜) + 2)) / (2 * (a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H2)) (H1)) (hn1)) (mul_ne_zero
        (by norm_num) ((L.pow.ne_zero _ _ H5)))
  have hn3 : 2 * a * c ^ 2 * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * a * c ^ 2 * ((k1 : 𝕜) / 2 + 1) = a * ((k1 : 𝕜) + 2) * c ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, Or.inr H5, H6⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.result rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (1
      * 4⁻¹) * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 5 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (1 * 4⁻¹)
      * (a + b * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨H4, Or.inr hp2.1, mul_ne_zero (H6) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H4, Or.inr H5, H6⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule016SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.conditions rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.result rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹ * (a + b * x ^ 2)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
          one_mul])
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := c * x) (e := 3 * 2⁻¹) (r := I.root (c * x) 2 * (c
      * x)) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn4 : I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) = P.pow (a + b
        * x ^ 2) (1 * 4⁻¹) * c * x * I.root (c * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H1)) (hn2)) ((L.root_ne_zero H4 hn3))
  have hn5 : b * I.root (c * x) 2 ≠ 0 := by
    rw [show b * I.root (c * x) 2 = b * I.root (c * x) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H4 hn3))
  refine ⟨⟨⟨Or.inr hp3.1, Or.inr H5⟩, hn4⟩, ⟨⟨⟨Or.inr hp1.1, H4, hn5⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c * x) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hs1 := L.root_sq _ H4
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : c = X2 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp
  field_simp
  ring

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule017SqrtXOverFourthRootOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + -1 * 1) (r := P.pow (c
      * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) * (c * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + -1
      * 1 + -1) (r := P.pow (c * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) * ((c
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + -1 * 2) (r := P.pow (c
      * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) * ((c * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => H1 (by linear_combination 2 * h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) = X2 at *
  generalize eD1 : (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real
