module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To126
public import OSR.SymDeriv
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.General
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion with
  id := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.id ++ "Nondegenerate", conditions := [.int (.var "m"), .gt (.var "m") (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.body
      rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_one hv⟩, hA⟩,
    ⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC⟩, hA⟩, fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hCn := K.ne_zero _ _ hC.self_of_nhds
  have hi := K.mul_pow_neg_one hd
  convert (h1.const_mul (P.pow d (-1))).add ((h2.const_mul (c * P.pow d (-1))).neg) using 1
  generalize P.pow d (-1) = Di at hi ⊢
  rw [K.pow_add_one n hCn, K.pow_eq_pow_mul_of_eq_add_nat hT m (m + -1) 1 (by push_cast; ring), pow_one]
  generalize P.pow t (m + -1) = X, P.pow (c + d * t) n = Y, P.pow (a + b * P.pow t 2) p = Z
  linear_combination (-(X * t * Y * Z)) * hi

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.body rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.integrals
  refine scaled_rewriting_holds_of_pointwise_eq C _ (Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared (.var "m")) (.pow (.var "c") (.var "n")) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, Toolkit.powerPOfAPlusBTimesXSquared, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, Toolkit.powerPOfAPlusBTimesXSquared, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, Toolkit.powerPOfAPlusBTimesXSquared, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.linearExpression, Defined, eval, hm, hn, hp, hd, two] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, Toolkit.linearExpression, Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared, Toolkit.powerPOfAPlusBTimesXSquared, Defined, IsDifferentiable, eval, Expr.varList, hm, hn, hp, hd, two]
  all_goals grind -ring

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_real_integer_exponents : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.Holds .real :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_complex_integer_exponents : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.Holds .complex :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion with
  id := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux   : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.body rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "d" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm] at hs
  have vm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn] at hs
  have vn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  have sm : intValue? (env "m"+(-1:ℝ))=some (jm+(-1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vn];push_cast;ring)
  have pos : 0 < env "m" := by
    have tmp := guards (rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have positive : 0<jm := by exact_mod_cast (show (0:ℝ)<jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul (((1:ℝ)*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hn,hp,sm,sn]
        have dom : jn < 0 → env "c"+env "d"*t ≠ 0 := by tauto
        rw [Toolkit.zpow_succ_eq_mul (env "c"+env "d"*t) jn dom,Toolkit.zpow_eq_zpow_add_neg_one_mul t jm positive]
        field_simp [nz]
        ring

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux   : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have nz2 : env "d" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have positiveRoot : ∀ᶠ z in 𝓝 t, 0<env "e"*z := by
    have d : ∀ᶠ z in 𝓝 t, 0≤env "e"*z := by
      filter_upwards [source] with z h
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h
      tauto
    have ht : 0<env "e"*t := by
      by_contra! h
      have zero := le_antisymm h d.self_of_nhds
      have tt : t=0 := (mul_eq_zero.mp zero).resolve_left nz
      subst t
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0:ℝ), 0≤env "e"*z ∧ 0<z).exists
        exact (not_lt.mpr hz) (mul_neg_of_neg_of_pos hn hv)
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] (0:ℝ), 0≤env "e"*z ∧ z<0).exists
        exact (not_lt.mpr hz) (mul_neg_of_pos_of_neg hp hv)
    exact (continuousAt_const (y := (0:ℝ))).eventually_lt (continuous_const.mul continuous_id).continuousAt ht
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,positiveRoot] with z h zpos <;> esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h ⊢
    all_goals
      have hz0 : z ≠ 0 := right_ne_zero_of_mul zpos.ne'
      simp_all [Real.sqrt_eq_zero']
      exact h.2.2.2.ne'
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues,nz,nz2]
    · have h := (h1.const_mul (((env "e")*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*(env "e")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real]
        have ht := positiveRoot.self_of_nhds
        have hR := Real.sq_sqrt ht.le
        have hR0 := (Real.sqrt_pos.mpr ht).ne'
        obtain ⟨_,_,hb,hq⟩ := hs
        generalize varR : Real.sqrt (env "e"*t) = R at hR hR0 ⊢
        generalize varQ : Real.sqrt (env "a"+env "b"*t^2) = Q at hq ⊢
        field_simp [hR0,hq,hb,nz,nz2]
        linear_combination (env "d") * hR

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ¬ ReductionHolds I "x" rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.body rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.result rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals := by
  let sample := fun s:String => (1:K)
  apply not_reductionHolds_of_residual_integrand_undefined sample (1:K) ?_ ?_ ?_
  · norm_num [rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some] at *
    all_goals tauto
  · refine ⟨rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_not_holds_real_integer_exponents : ¬ rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.Holds .real := rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_not_holds_complex_integer_exponents : ¬ rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion.Holds .complex := rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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

/-- 1.1.2.8 #183 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_not_holds_real :
    ¬rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting] at hΦ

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
              | positivity))

/-- 1.1.2.8 #169 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_not_holds_real :
    ¬rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting h
    (fun s => 1)
    (by real_defined [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational]
    at hΦ

/-- 1.1.2.8 #172 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_real :
    ¬rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational]
    at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #167: rewriting as another integral. -/
theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
      rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result
      rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp

theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #188: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A square root of `e x` that is defined near `t` is taken at `e t ≠ 0`. -/
theorem Section01_01_02_08.real_radicand_ne_zero_of_eventually_rootDefined (e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, FieldInterpretation.real.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -s / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -s / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [mul_div_cancel₀ _ he] at hs
  simp only [FieldInterpretation.real] at hs
  linarith [hs.2, Set.mem_Ioi.1 hp]

theorem Section01_01_02_08.complex_radicand_ne_zero_of_eventually_rootDefined (e t : ℂ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, FieldInterpretation.complex.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -(s : ℂ) / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -(s : ℂ) / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hp := Set.mem_Ioi.1 hp
  rw [mul_div_cancel₀ _ he] at hs
  simp only [FieldInterpretation.complex] at hs
  rcases hs.2 with hs | hs
  · rw [Complex.mem_slitPlane_iff] at hs
    simp at hs
    linarith
  · simp at hs
    exact hp.ne' hs

theorem Section01_01_02_08.real_root_sq (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2) :
    FieldInterpretation.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem Section01_01_02_08.complex_root_sq (u : ℂ) (_ : FieldInterpretation.complex.rootDefined u 2) :
    FieldInterpretation.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #106: `x / (c + d x) = (1 - c / (c + d x)) / d` next to two square roots. -/
theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (square : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u)
    (inner : ∀ e t : 𝕜, e ≠ 0 → (∀ᶠ v in 𝓝 t, I.rootDefined (e * v) 2) → e * t ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hd⟩ := hcs
  obtain ⟨hR, hQ, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have het := inner e t he hR
  have hr (x : 𝕜) (h : I.rootDefined (e * x) 2) (h0 : x ≠ 0) : I.root (e * x) 2 ≠ 0 :=
    fun h' => mul_ne_zero he h0 (by rw [← square _ h, h']; ring)
  have hR1 : ∀ᶠ x in 𝓝 t, I.root (e * x) 2 ≠ 0 := by
    filter_upwards [hR, eventually_ne_nhds (right_ne_zero_of_mul het)] with x h h0 using hr x h h0
  obtain ⟨hC0, hQ0⟩ := hz.self_of_nhds
  have hR0 := hR1.self_of_nhds
  have hr2 := square _ hR.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨h.1, h.2.2⟩⟩,
    ⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e * d⁻¹)).add (h2.const_mul (-(c * e * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e * t) 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  generalize hzC : c + d * t = C at hC0 ⊢
  field_simp
  rw [← hzC]
  linear_combination d * hr2

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Section01_01_02_08.real_root_sq Section01_01_02_08.real_radicand_ne_zero_of_eventually_rootDefined

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section01_01_02_08.complex_root_sq Section01_01_02_08.complex_radicand_ne_zero_of_eventually_rootDefined

omit [CharZero 𝕜] in
/-- Release #112 with `d = 0`: the constant factor `c^n`. -/
theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.body
      rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨-, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨hC.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow c n) using 1
  ring

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_real : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H6 (by push_cast; ring)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (c + d * x) 2
      * (c + d * x) ^ k1) k1 H6
      (by ring) (by rw [hb1])
  have hz1 : c ^ (k1 + 1) = c ^ k1
      * c := zpow_eq_of_exponent_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : (c + d * x) ^ (k1 + 1) = (c + d * x) ^ k1 * (c + d
      * x) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (hn2) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨⟨hr1, H7⟩, hn4⟩, ⟨hp2.1, hp3.1⟩, hn1⟩, hp2.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((c + d * x) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨hp1.1, H7, hn2⟩, ⟨hp2.1, hp3.1⟩, hn1⟩, hp2.1, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, ⟨k2, hi2⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H9 (by ring)
  have hz1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b
      * x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹ := hz2
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b
      * x ^ 2) 2 * ((a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb2])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hp3.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))⟩, hp1.1, hp4.1⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k3 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k2 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  generalize (a + b * x ^ 2) ^ k1 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.conditions rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.body rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.result rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  have hn2 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨⟨hr1, H7⟩, hn2⟩, ⟨⟨hp2.1, hp3.1⟩, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_real : rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_complex : rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .complex := rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.conditions rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.body rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.result rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((c + d * x) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨hp1.1, H7, (L.root_ne_zero H7 hr2)⟩, ⟨hp2.1, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_real : rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .real := rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_complex : rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion.HoldsForAllExponents .complex := rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.body rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.result rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨ha0, hb⟩, ha, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_mul_eq_root_mul_root _ _ ha h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_mul_of_positive_weighted_sum (1 + -1 * r * x) (1 + r * x) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  have h15 := L.root_of_pos a ha
  have h16 := L.root_ne_zero h15.1 h15.2
  rw [h10, h12.2 h9] at h0 ⊢
  have h17 : x * I.root (c + d * x) 2 * I.root (1 + -1 * r * x) 2 * I.root (1 + r * x) 2 ≠ 0 :=
    fun h => h0 (by linear_combination I.root a 2 * h)
  exact ⟨⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h17⟩, ⟨h15.1, h16⟩, by
    rw [one_mul, one_mul, one_mul, ← mul_inv]; exact congrArg _ (by ring)⟩

theorem rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_real : rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_complex : rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi01_01_02_08Rule120OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.conditions rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.body rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.result rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hn3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn5 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn7 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn8 : e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn7)
  have hn9 : 2 * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * e * ((k2 : 𝕜) / 2 + 1) = e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn7)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn4⟩, ⟨⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hp6.1⟩, hn5⟩,
      ⟨⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hr1⟩, H9⟩, hn8⟩, hn9⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn10 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex :=
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.body rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.result rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn4 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H1)) (hn4)
  have hn6 : 2 * a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * a * e * ((k2 : 𝕜) / 2 + 1) = a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H5) (H1)) (hn4)
  have hn7 := L.ne_zero_of_root_ne_zero H9 H10
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn1⟩, ⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hn2⟩, ⟨⟨⟨⟨⟨⟨hp2.1,
      hp3.1⟩, hr1⟩, H9⟩, hn5⟩, hn6⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn4)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : -(b * x ^ 2) + X5 ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex :=
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed square-root ratio, with the new radicand off its cut. -/
def rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  description := "Square-root normalization away from the cut of the new radicand" }

def rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = 4`, `c = d = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  casesm* _ ∧ _
  have hA : a ≠ 0 := by assumption
  have hB : b ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + b * x ^ 2 * a⁻¹
  have fac : ∀ x, U x = a⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA] <;> ring
  have hd : HasDerivAt W (b * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U] <;> ring
  refine ⟨⟨.of_forall (fun _ => by first | exact hA | exact ⟨hA, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Factor the quadratic when the constant discriminant root is defined. -/
def rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant : CalculusRule := { rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant"
  conditions := rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))]
  description := "Factor the quadratic when the constant discriminant root is defined" }

def rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads : List HeadSemantics := []

/-- Instance: `a = c = d = e = 1`, `b = -1`, at `x = 1/2`. -/
theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have onePos : I.lt 0 1 := by simpa using O.lt_nat 1 one_ne_zero
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc t hF => ?_) (fun _ _ _ _ _ _ => rfl)
  simp only [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  try simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  casesm* _ ∧ _
  have hW : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hD : I.rootDefined (-1 * b * a⁻¹) 2 := by assumption
  have hq := L.root_sq _ hD
  generalize I.root (-1 * b * a⁻¹) 2 = q at *
  have ha : I.lt 0 a := by assumption
  have ha0 := (O.root_of_pos a ha).2
  have nprod : I.root (e * t) 2 * (c + d * t) * I.root (a + b * t ^ 2) 2 ≠ 0 := by assumption
  have w0 := (L.radicand_ne_zero_of_root_ne_zero ⟨hW, right_ne_zero_of_mul nprod⟩).2
  have eW : a * (a⁻¹ * (a + b * t ^ 2)) = a + b * t ^ 2 := by field_simp
  have hNorm := O.root_mul_eq_root_mul_root a (a⁻¹ * (a + b * t ^ 2)) ha (eW.symm ▸ hW)
  rw [eW] at hNorm
  have eUV : (1 + -1 * q * t) * (1 + q * t) = a⁻¹ * (a + b * t ^ 2) := by
    have hinv := mul_inv_cancel₀ ha0
    linear_combination -t^2 * hq - hinv
  have hUV := O.root_mul_of_positive_weighted_sum (1 + -1 * q * t) (1 + q * t) 1 1 onePos onePos (by ring)
  have hUVd := hUV.1.1 (eUV.symm ▸ hNorm.1)
  have hUVeq := hUV.2 (eUV.symm ▸ hNorm.1)
  rw [eUV] at hUVeq
  have hW_eq := hNorm.2.trans (congrArg (I.root a 2 * ·) hUVeq)
  obtain ⟨hU, hV⟩ := hUVd
  have UV0 := eUV.symm ▸ mul_ne_zero (inv_ne_zero ha0) w0
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, left_ne_zero_of_mul UV0⟩).2.2.2
  have vR := (L.root_sq_eq_and_root_ne_zero ⟨hV, right_ne_zero_of_mul UV0⟩).2.2.2
  have aD := (O.root_of_pos a ha).1
  have aR := (L.root_sq_eq_and_root_ne_zero ⟨aD, ha0⟩).2.2.2
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  rw [hW_eq]
  generalize I.root (1 + -1 * q * t) 2 = U at uR ⊢
  generalize I.root (1 + q * t) 2 = V at vR ⊢
  generalize I.root a 2 = A at aR ⊢
  field_simp

end

end OSR.Rubi
