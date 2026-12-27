module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.Algebraic
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_04.RuleLemmas
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex : rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
