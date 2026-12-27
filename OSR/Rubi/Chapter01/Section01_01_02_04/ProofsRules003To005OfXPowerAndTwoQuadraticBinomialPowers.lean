module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.Algebraic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_04.RuleLemmas
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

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

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
