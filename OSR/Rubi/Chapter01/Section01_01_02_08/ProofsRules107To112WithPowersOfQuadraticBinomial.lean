module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues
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

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents
