module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To126
public import OSR.SymDeriv
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SignCalc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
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

theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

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
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution] at eq
      subst g
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "e")*t := by tauto
  have sq : (Real.sqrt ((env "e")*t))^2 = (env "e")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "e")*t))^4 = ((env "e")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "e")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : (((env "a")*((env "e")^2))+((env "b")*((Real.sqrt ((env "e")*t))^4)))≠0 := by
    simplifyExpr [sq,fourth]
    have nzP : env "a"+env "b"*t^2≠0 := by tauto
    convert mul_ne_zero (pow_ne_zero 2 nz) nzP using 1
    ring
  have cv : ContinuousAt (fun u:ℝ=>(((env "a")*((env "e")^2))+((env "b")*(u^4)))) (Real.sqrt ((env "e")*t)) := by fun_prop
  have nearH := cv.eventually_ne residue
  constructor
  · intro i mem
    simp only [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution] at eq
      subst g
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs "x" "I1" t=(Real.sqrt ((env "e")*t)) := by simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      try dsimp at hu
      exact hu
  · intro Φ deriv
    have slope := deriv (rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "e")*z) (env "e") t := by simpa using (hasDerivAt_id t).const_mul (env "e")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        have nzP : env "a"+env "b"*t^2≠0 := by tauto
        have hscale : env "a"*env "e"^2+env "b"*(env "e"*t)^2 = env "e"^2*(env "a"+env "b"*t^2) := by ring
        rw [hscale]
        field_simp [*]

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
open OSR OSR.Calculus Filter Topology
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

omit [CharZero 𝕜] in
/-- 1.1.2.8 #97: splitting into two integrals. -/
theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  field_simp

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.2.8 #99: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  have hg4 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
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
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r29` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #29: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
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

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r103` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #103: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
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

theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r106` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #106: raising `m` by 1. -/
theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r98` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #98: raising `m` by 1. -/
theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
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

theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule030XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r104` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #104: raising `p` by 1. -/
theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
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

theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_02_08.real_root_sq_and_hasDerivAt (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.real.root w 2) (1 / (2 * FieldInterpretation.real.root u 2)) u := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem Section01_01_02_08.complex_root_sq_and_hasDerivAt (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.complex.root w 2) (1 / (2 * FieldInterpretation.complex.root u 2)) u := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

theorem Section01_01_02_08.real_eventually_rootDefined_and_root_ne_zero (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
  (h0 : FieldInterpretation.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.real.rootDefined w 2 ∧ FieldInterpretation.real.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

theorem Section01_01_02_08.complex_eventually_rootDefined_and_root_ne_zero (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, FieldInterpretation.complex.rootDefined w 2 ∧ FieldInterpretation.complex.root w 2 ≠ 0 := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymbolicDerivative.FnC.sqrt_ne_zero hw⟩

/-- Release #39: the substitution `u = sqrt (e x)`. -/
theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.conditions rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.body
      rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.result rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.integrals rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hR, hD⟩ := hF
  obtain ⟨hR0, hA0⟩ : I.root (e * t) 2 ≠ 0 ∧ a + b * t ^ 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have he : e ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : a * e ^ 2 + b * I.root (e * t) 2 ^ 4 = e ^ 2 * (a + b * t ^ 2) := by
    rw [show I.root (e * t) 2 ^ 4 = (I.root (e * t) 2 ^ 2) ^ 2 by ring, hr2]; ring
  have hc : ContinuousAt (fun u : 𝕜 => a * e ^ 2 + b * u ^ 4) (I.root (e * t) 2) := by fun_prop
  have hne := hc.eventually_ne (h4 ▸ mul_ne_zero (pow_ne_zero 2 he) hA0)
  refine ⟨⟨hR, hne.mono fun u h => Or.inl h⟩, fun Φ hΦ => ?_⟩
  have di : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  convert (hΦ.comp t (dr.comp t di)).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root (e * t) 2 = R at *
  generalize a + b * t ^ 2 = A at *
  field_simp

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_real : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_08.real_root_sq_and_hasDerivAt

theorem rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule039LinearOverProductOfSqrtXAndQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_08.complex_root_sq_and_hasDerivAt

/-- Release #41: the substitution `u = sqrt x`. -/
theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.conditions rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.body
      rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.result rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.integrals rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  obtain ⟨hR0, hQ0⟩ : I.root t 2 ≠ 0 ∧ I.root (a + b * t ^ 2) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have h4 : a + b * I.root t 2 ^ 4 = a + b * t ^ 2 := by
    rw [show I.root t 2 ^ 4 = (I.root t 2 ^ 2) ^ 2 by ring, hr2]
  have hc : ContinuousAt (fun u : 𝕜 => a + b * u ^ 4) (I.root t 2) := by fun_prop
  have hn := hc.eventually (h4 ▸ near _ hQ.self_of_nhds hQ0)
  refine ⟨⟨hR, hn.mono fun u h => h.1, hn.mono fun u h => Or.inl h.2⟩, fun Φ hΦ => ?_⟩
  convert (hΦ.comp t dr).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root t 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  field_simp

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_08.real_root_sq_and_hasDerivAt Section01_01_02_08.real_eventually_rootDefined_and_root_ne_zero

theorem rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule041LinearOverProductOfSqrtXAndSqrtQuadraticBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_08.complex_root_sq_and_hasDerivAt Section01_01_02_08.complex_eventually_rootDefined_and_root_ne_zero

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
theorem rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator_not_holds_complex :
    ¬rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionSplitNumerator.HoldsForAllExponents .complex := by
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

/-- Release #48: at `a = c = 0`, `b = d = m = 1`, `n = -1`, `p = 3/2` and `x = 1` the integrand
`x x^(-1) (x^2)^(3/2)` is defined, but the result contains `0^(-1)`. -/
theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_real : ¬rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
    refine ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h0.mono fun x h => Or.inl (pow_pos h 2)⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals,
      HasDerivAt (Φ i.1) (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1)
      ((rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hG

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_complex : ¬rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    refine ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
      (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h1.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1)
      ((rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hG

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (2 * k2 + 2) = (d ^ k2) ^ 2
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k2) H2 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp8 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + 2) (r := (d ^ k2) ^ 2 * d ^ 2) (2
      * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_eq_of_exponent_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hz15 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp12 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k1 : 𝕜)) (r := (d ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (hz15)
  have hz16 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp13 := L.pow_eq_of_zpow_eq (v := x) (e := -1
      * (k1 : 𝕜)) (r := (x ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz16)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz17 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp14 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz17])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hp1.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨hp10.1, hp11.1⟩, hp12.1⟩,
      hp13.1⟩, hp14.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩,
      hp8.1, hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx9 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx10 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx11 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule050XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination e * h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨Hg1, H1, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule045XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (-k1 + 2 * k2 + 2) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 2 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 2) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 2) (-k1 + 2 * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_eq_of_exponent_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hp12 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp13 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp10.1, hp11.1⟩, ⟨hp12.1, hp1.1⟩,
      hp13.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩, hp8.1,
      hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx9 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx10 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨⟨H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H3)⟩, H5⟩,
      ?_⟩
  have hx1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule051XTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, Ho3, ⟨k3, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hk1 : 1 < k1 := (S.lt_int 1 k1).1 (by simpa using Ho1)
  have hk2 : -2 < k2 := (S.lt_int (-2) k2).1 (by simpa using Ho2)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k1 + k2 - 1 by omega)
  have hj : (k1 : 𝕜) + k2 - 1 = j := by exact_mod_cast congrArg (Int.cast (R := 𝕜)) hj
  have H7 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 ≠ 0 := fun h =>
    O.combination _ _ _ _ 1 1 j (by decide) Ho3 Ho3 (by push_cast; linear_combination h - hj)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (k1 + k2 - 1) = x ^ k1 * x ^ k2
      * x⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := x ^ k1 * x ^ k2
      * x⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + k2 - 2) = x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1 * x ^ k2
      * (x ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k3 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k3 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp2.1, hp3.1, hp8.1⟩, hp3.1, hp9.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, hp5.1⟩,
      mul_ne_zero (H5) (H7)⟩, mul_ne_zero (H5) (H7)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) ((k3 : 𝕜) / 2) = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize x ^ k1 = X5 at *
  generalize eD1 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * ((k3 : 𝕜) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
    rubi01_01_02_08Rule026XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real
