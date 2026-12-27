module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.QuadraticBinomialReductionCopies
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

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

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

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

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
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
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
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
    rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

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
