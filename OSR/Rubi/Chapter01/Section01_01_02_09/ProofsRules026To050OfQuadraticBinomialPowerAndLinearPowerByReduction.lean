module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Toolkit.Statements
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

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

def rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule := {rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm with
  id := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.id++"Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+(env "a"*(env "g"^2)))*(env "m"+1))+(2*env "c"*env "f"*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Toolkit.zpow_succ_eq_mul (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Toolkit.hasDerivAt_zpow_succ du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Toolkit.zpow_succ_eq_mul (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "c"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Toolkit.hasDerivAt_zpow_succ du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm,rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*env "c"*env "f")+(2*env "c"*env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq0 + (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq1

theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open Calculus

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

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.1.2.9 #116: rewriting as another integral. -/
theorem rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hk1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 3 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.1.2.9 #119: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hk2, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (d + e * t) (m + 2) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #31: raising `m` by 1. -/
theorem rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn3, hk2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  have hk : m * (d * g + -(e * f)) * (c * d ^ 2 + a * e ^ 2) = 0 := by
    simpa only [mul_eq_zero] using hk1
  push_cast
  linear_combination W3 * W4 * hk

theorem rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule034LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.1.2.9 #126: lowering `m` by 1. -/
theorem rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule050LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.1.2.9 #123: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (d + e * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule047LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm _root_.OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #26: the integral of a trinomial product that has one term. -/
theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.body
      rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hm⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_affine_pow_div hLi.self_of_nhds).const_mul (g ^ 2)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) =
      c * e * (m + 2 * p + 3) * (f + g * t) ^ 2 := by
    linear_combination h2 + (2 * c * f + 2 * c * g * t) * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * (g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) +
      (p + 1) * (c * (2 * t)) * (d + e * t))) / (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp

theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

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
open Calculus

/-- RUBI 1.1.2.9, Toolkit.Statements.Helpers.integrationRecovered_source rule 36 (OSR legacy ID). -/
def rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedForm : CalculusRule := { rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03 with
  id := "integration.rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedForm"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:36"
  priority := 100641
  description := "RUBI 1.1.2.9, source rule 36 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:36"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#36" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.conditions ++
    [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents
