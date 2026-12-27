module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion with
  id := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.conditions rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body
      rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.result rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at *
  obtain ⟨hE, hA⟩ := hF
  refine ⟨⟨⟨hE, hA⟩, hE.mono fun v hv => K.defined_add_one hv, hA⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  have hEn := K.ne_zero _ _ hE.self_of_nhds
  have hi := K.mul_pow_neg_one hcs
  convert (h1.const_mul c).add (h2.const_mul (d * P.pow e (-1))) using 1
  generalize P.pow e (-1) = Di at hi ⊢
  rw [K.pow_add_one m hEn]
  generalize P.pow (e * t) m = X, P.pow (a + b * P.pow t 2) p = Y
  linear_combination (-(X * Y * d * t)) * hi

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.conditions rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.body rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.result rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared (.var "m")) (Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared (Toolkit.exponentPlusOne "m"))
    (Toolkit.variableTimesPowerMOfE "c") (Toolkit.variableTimesPowerMOfE "d") (by decide) (by decide) ?_
  intro env _ t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, Toolkit.powerPOfAPlusBTimesXSquared, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, Toolkit.powerPOfAPlusBTimesXSquared, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.linearExpression, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, Toolkit.linearExpression, Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared, Toolkit.variableTimesPowerMOfE, Toolkit.powerPOfAPlusBTimesXSquared, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hm, hp, Toolkit.toInt_add_one hm, two]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero t m (by grind), mul_zpow]
  ring

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_holds_real_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.Holds .real :=
  rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_holds_complex_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.Holds .complex :=
  rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.complex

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

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.conditions rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.result rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  have sm : I.toInt? (env "m"+(1:K))=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul ((env "c"))).add (h2.const_mul (((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,im,i2,i3,i4,hm,hp,sm]
        have dom : jm<0 → (env "e"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "e"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_succ_eq_mul (env "e"*t) jm dom]
        field_simp [nz]

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.Holds .complex := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Release #43 with the scale taken out: at `a = 1`, `e = -1`, `m = 1/2`, all other constants `0`
and `x = -1` the integrand is defined, but the integrals contain `x^(1/2)` and `x^(3/2)`. -/
theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_not_holds_real :
    ¬rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.body := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x < 0 := gt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  rcases hI.1 with h | h
  · linarith
  · exact Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num) h

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_not_holds_off_all_cuts :
    ¬rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.HoldsOffAllCuts .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.body := by
    simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), -x ∈ Complex.slitPlane :=
      continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hI
  rcases hI.1 with h | h
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num) h

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 - 1) = e ^ k1 * e⁻¹ * (x ^ k1 * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (e * x) m * (e ^ k1
      * e⁻¹ * (x ^ k1 * x⁻¹))) 1 (k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : e ^ (k1 - 2) = e ^ k1
      * (e ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (e * x) ^ (k1 - 2) = e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (e * x) m
      * (e ^ k1 * (e ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹))) 1 (k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1 * (x ^ 2)⁻¹) (k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H10⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩,
      mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + (k1 : 𝕜) + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents
