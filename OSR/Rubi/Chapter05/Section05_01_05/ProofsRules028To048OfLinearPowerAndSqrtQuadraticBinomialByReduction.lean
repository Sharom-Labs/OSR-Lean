module

public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.ReductionScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule := {rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution with id := rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.id ++ "Nondegenerate", conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.body rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.result rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.substs
  intro env gs t source
  have gE := gs _ (show rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have gM := gs _ (show rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gM
  have gD := gs _ (show rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gD
  have hc := gs _ (show rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[5]! ∈ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq_some_iff _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sin (Real.arcsin (env "c"*t)) = env "c"*t := Real.sin_arcsin bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arcsin (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sin u) (y:=Real.arcsin (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arcsin (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals[0]! ∈ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals by simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution])
    norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,substitutedValueAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
open OSR OSR.Calculus

def rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule := {rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution with id := rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.id ++ "Nondegenerate", conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.body rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.result rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.substs
  intro env gs t source
  have gE := gs _ (show rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have gM := gs _ (show rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gM
  have gD := gs _ (show rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gD
  have hc := gs _ (show rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[5]! ∈ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq_some_iff _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.cos (Real.arccos (env "c"*t)) = env "c"*t := Real.cos_arccos bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arccos (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.cos u) (y:=Real.arccos (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arccos (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals[0]! ∈ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals by simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution])
    norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,substitutedValueAt,hm,hn,m1] at slope ⊢
    have derivative := ((slope.comp t curve).const_mul ((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹)).neg
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem Section05_01_05.c_ne_zero_of_arcsin_root_subst_defined (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined FieldInterpretation.real ρ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.result)
    (res : Defined FieldInterpretation.real (Function.update ρ "x" (substitutedValueAt .real ρ rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.substs "x" "I1" t)) (rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,substitutedValueAt,FieldInterpretation.real,z,hm,Real.arccos_zero] at res
  · norm_num [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,z,m1,zero_zpow _ zero] at scale

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem Section05_01_05.c_ne_zero_of_arccos_root_subst_defined (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined FieldInterpretation.real ρ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.result)
    (res : Defined FieldInterpretation.real (Function.update ρ "x" (substitutedValueAt .real ρ rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.substs "x" "I1" t)) (rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,substitutedValueAt,FieldInterpretation.real,z,hm,Real.arccos_zero] at res
  · norm_num [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,z,m1,zero_zpow _ zero] at scale

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem Section05_01_05.c_ne_zero_of_arcsinh_root_subst_defined (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined FieldInterpretation.real ρ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.result)
    (res : Defined FieldInterpretation.real (Function.update ρ "x" (substitutedValueAt .real ρ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.substs "x" "I1" t)) (rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,substitutedValueAt,FieldInterpretation.real,z,hm,Real.arccos_zero] at res
  · norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,z,m1,zero_zpow _ zero] at scale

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #35: rewriting as another integral. -/
theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
      (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
      rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.result
      rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate, rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_of_toInt?_of_ne_zero (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.sin (I.fn UnaryOperation.arcsin (c * t)) = c * t := by
    exact iv.sin_arcsin _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsin (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arcsin (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsin (c * t)), P.powDefined (c * f + g * I.sin x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.sin _) (hasDerivAt_id' (I.fn UnaryOperation.arcsin (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.sin (I.fn UnaryOperation.arcsin (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arcsin (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs50
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = I.root d 2 * I.root (1 + (-(c * t) ^ 2)) 2 :=
    by
    have h := ic.arcsin_root _ hbb.self_of_nhds
    rw [show 1 - (c * t) ^ 2 = 1 + (-(c * t) ^ 2) by ring] at h
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c * t) ^ 2)) by ring]
    exact rm.root _ _ (by tauto) h
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real : rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

omit [CharZero 𝕜] in
/-- 5.1.5 #36: rewriting as another integral. -/
theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
      (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
      rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.result
      rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate, rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_of_toInt?_of_ne_zero (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.cos (I.fn UnaryOperation.arccos (c * t)) = c * t := by
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (c * f + g * I.cos x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.cos _) (hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.cos (I.fn UnaryOperation.arccos (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arccos (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs50
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).fun_neg).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = I.root d 2 * I.root (1 + (-(c * t) ^ 2)) 2 :=
    by
    have h := ic.arcsin_root _ ((ic.arccos_iff _).1 hbb.self_of_nhds)
    rw [show 1 - (c * t) ^ 2 = 1 + (-(c * t) ^ 2) by ring] at h
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c * t) ^ 2)) by ring]
    exact rm.root _ _ (by tauto) h
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real : rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #33: rewriting as the same integral. -/
theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex :=
  rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #34: rewriting as the same integral. -/
theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex :=
  rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccos (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccos (c * x) * b) ^ k2
      * (a + I.fn .arccos (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k2 * (a + I.fn .arccos (c
      * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k2 : 𝕜) + 1) = b * c * I.root d 2 * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hp6.1, H8, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8)))) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H8))))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1 * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real := rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz3 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_eq_of_exponent_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d ^ k2 * d) * ((c * x - 1) ^ k2 * (c * x - 1))
      * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hz5 : (a + I.fn .arcsin (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k3
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k3 * (a + I.fn .arcsin (c
      * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz5])
  have hz6 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp7 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hp9 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn4 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn4)
  have hn6 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn5⟩, (L.root_of_pos _ Hg2).1, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H9 hn6 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_eq_add_mul_sub (-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H9)))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1 * (c * x - 1) * (c
      * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize (c * x - 1) ^ k2 = X6 at *
  generalize (c * x + 1) ^ k2 = X7 at *
  generalize (a + X1 * b) ^ k3 = X8 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X9 at *
  generalize I.root d 2 = X10 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .real := rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz3 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_eq_of_exponent_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d ^ k2 * d) * ((c * x - 1) ^ k2 * (c * x - 1))
      * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hz5 : (a + I.fn .arccos (c * x) * b) ^ (k3 + 1) = (a + I.fn .arccos (c * x) * b) ^ k3
      * (a + I.fn .arccos (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k3 * (a + I.fn .arccos (c
      * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz5])
  have hz6 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp7 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hp9 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn4 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn4)
  have hn6 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn5⟩, (L.root_of_pos _ Hg2).1, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H9 hn6 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9)))) (by ring)
  refine eq_of_eq_add_mul_sub (-((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H9))))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1 * (c * x - 1) * (c
      * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize (c * x - 1) ^ k2 = X6 at *
  generalize (c * x + 1) ^ k2 = X7 at *
  generalize (a + X1 * b) ^ k3 = X8 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X9 at *
  generalize I.root d 2 = X10 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real := rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (S : PositiveScaleLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.conditions rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.body
        rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.result rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real :=
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex :=
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n * (a + b * I.fn .arccos (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7)))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7))) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_real : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_complex : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k1
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k1 * (a + I.fn .arcsin (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsin ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsin (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.conditions rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.body
        rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.result rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k1
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k1 * (a + I.fn .arcsin (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsin ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsin (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccos (c * x) * b) ^ (k1 + 1) = (a + I.fn .arccos (c * x) * b) ^ k1
      * (a + I.fn .arccos (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k1 * (a + I.fn .arccos (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arccos ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9)))) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arccos (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi
