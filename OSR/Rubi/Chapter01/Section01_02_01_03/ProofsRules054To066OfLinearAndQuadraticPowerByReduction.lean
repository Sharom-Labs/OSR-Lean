module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_03.Lemmas
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^2))+((env "c")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^2))+((env "c")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution] at eq
      subst g
      simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.substs "x" "I1" t), _
      have eq : substitutedValueAt FieldInterpretation.real env rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',assignmentWithSubstitutedIntegralValues,Function.comp_def]
      · simplifyExpr [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution,substitutedValueAt,Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real  :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ha := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ha
  have hd := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at hd
  have hc := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at hc
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn,hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hp
  have hsum : intValue? (env "m"+env "p")=some (jm+jp) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hn,hp,hsum] at source ⊢
  have d0 := ne_of_gt hd
  have e0 : env "e"≠0 := by
    intro h
    rw [h] at rel
    simp [hc.ne,d0] at rel
  have fac := quadratic_eq_mul_linear_of_root (env "a") (env "b") (env "c") (env "d") (env "e") z d0 e0 rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "d"+env "e"*z) jm jp (by grind) (fun h => (parts h).1)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real)

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_02_01_03.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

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

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) (cs : List Condition) (hs : Condition.ne (.var "e") (.int 0) ∈ cs) :
    ReductionHolds I "x" cs rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.body rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.result rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.integrals := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.linearPowerTimesPowerPOfQuadraticABC (.var "m")) (Toolkit.linearPowerTimesPowerPOfQuadraticABC (Toolkit.exponentPlusOne "m"))
    (Toolkit.linearRemainderAfterDivision "d" "e" "f" "g") (Toolkit.quotientOfVariables "e" "g") (by decide) (by decide) ?_
  intro env hcs t hF
  have he := hcs _ hs
  norm_num [Condition.Holds, Defined, eval] at he
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision, Toolkit.linearExpression, Toolkit.powerPOfQuadraticABC, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision, Toolkit.linearExpression, Toolkit.powerPOfQuadraticABC, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision, Toolkit.linearPowerTimesPowerPOfQuadraticABC, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hm, hp, Toolkit.toInt_add_one hm, Toolkit.toInt_neg_one, two, he]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ m h0.1, Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "d") _ (env "f") (env "g") t he]
  ring

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real_integer_exponents : rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex_integer_exponents : rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .complex :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real_integer_exponents : rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex_integer_exponents : rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .complex :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real_integer_exponents : rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex_integer_exponents : rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.Holds .complex :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.conditions (by simp [rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- Transfer a linear factor by increasing the exponent of the first Toolkit.Statements.linearParts_affine base by one. -/
theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cs : List Condition) (he_mem : Condition.ne (.var "e") (.int 0) ∈ cs) :
    ReductionHoldsForAllExponents I P "x" cs rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.body rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.result
      rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have he := hcs _ he_mem
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at he
  simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision, Toolkit.linearPowerTimesPowerPOfQuadraticABC, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, Toolkit.linearRemainderCombinationOfIntegrals, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨⟨hL, hQ⟩, ⟨hL.mono fun _ h => K.defined_add_one h, hQ⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  rw [K.pow_add_one m (K.ne_zero _ _ hL.self_of_nhds)] at h2
  simp only [K.pow_neg_one]
  convert (h1.const_mul (f - d * (g * e⁻¹))).add (h2.const_mul (g * e⁻¹)) using 1
  rw [Toolkit.linear_eq_remainder_add_ratio_mul_linear d e f g t he]
  ring

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real : rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ (by simp [rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex : rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ (by simp [rubi01_02_01_03Rule054LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real : rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ (by simp [rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex : rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ (by simp [rubi01_02_01_03Rule055LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_real : rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

theorem rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_complex : rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ (by simp [rubi01_02_01_03Rule057LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutDivision])

/-- For a noninteger exponent, a positive quadratic forces both linear factors
to be positive: their positive intercepts and opposite slopes exclude two negative factors. -/
theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.body
    rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, ha, hd, hc⟩ := hcs
  change 0 < a at ha
  change 0 < d at hd
  change c < 0 at hc
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have hd0 : d ≠ 0 := ne_of_gt hd
  have he0 : e ≠ 0 := by
    intro hz
    have h : c * d ^ 2 = 0 := by simpa [hz] using hrel
    exact (mul_ne_zero (ne_of_lt hc) (pow_ne_zero _ hd0)) h
  have factor (z : ℝ) : (d + e * z) * (a * d⁻¹ + c * e⁻¹ * z) = a + b * z + c * z ^ 2 := by
    field_simp
    linear_combination z * hrel
  have step (z : ℝ) (h₁ : PowerExtension.real.powDefined (d + e * z) m)
      (h₂ : PowerExtension.real.powDefined (a + b * z + c * z ^ 2) p) :
      PowerExtension.real.powDefined (d + e * z) (m + p) ∧
      PowerExtension.real.powDefined (a * d⁻¹ + c * e⁻¹ * z) p ∧
      PowerExtension.real.pow (d + e * z) (m + p) * PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * z) p =
        PowerExtension.real.pow (d + e * z) m * PowerExtension.real.pow (a + b * z + c * z ^ 2) p := by
    rw [← factor] at h₂ ⊢
    generalize hU : d + e * z = U, hV : a * d⁻¹ + c * e⁻¹ * z = V at h₁ h₂ ⊢
    have hUV : U * V ≠ 0 := K.ne_zero _ _ h₂
    have hpow : PowerExtension.real.powDefined U p ∧ PowerExtension.real.powDefined V p ∧
        PowerExtension.real.pow (U * V) p = PowerExtension.real.pow U p * PowerExtension.real.pow V p := by
      rcases h₂ with hpos | ⟨-, j, rfl⟩
      · have hUpos : 0 < U := by
          by_contra! hUneg
          have hex : e * z ≤ -d := by linarith
          have hratio : c / e ^ 2 < 0 := div_neg_of_neg_of_pos hc (sq_pos_of_ne_zero he0)
          have hR : c * e⁻¹ * z = (c / e ^ 2) * (e * z) := by field_simp
          have hapos : 0 < a * d⁻¹ := mul_pos ha (inv_pos.mpr hd)
          have hVpos : 0 < V := by
            rw [← hV, hR]
            exact add_pos hapos (mul_pos_of_neg_of_neg hratio (lt_of_le_of_lt hex (by linarith)))
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hUneg hVpos.le)) hpos
        have hVpos := pos_of_mul_pos_right hpos hUpos.le
        exact ⟨Or.inl hUpos, Or.inl hVpos, Real.mul_rpow hUpos.le hVpos.le⟩
      · exact ⟨K.int_defined _ j (left_ne_zero_of_mul hUV), K.int_defined _ j (right_ne_zero_of_mul hUV),
          by simp [PowerExtension.real, Real.rpow_intCast, mul_zpow]⟩
    obtain ⟨hUp, hVp, hprod⟩ := hpow
    obtain ⟨hs, hsum⟩ := Section01_02_01_03.real_pow_add U m p h₁ hUp
    exact ⟨hs, hVp, by rw [hprod, hsum, mul_assoc]⟩
  refine ⟨⟨⟨?_, hM⟩, ⟨⟨Or.inl hd0, Or.inl he0⟩, ?_⟩⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).1
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  have heq := (step t hL.self_of_nhds hQ.self_of_nhds).2.2
  convert h using 1
  linear_combination -PowerExtension.real.pow (f + g * t) n * heq

/-- The square-root substitution is valid on the complex slit plane. -/
theorem rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_complex_integer_exponents : rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .complex := by
  intro env _ t source
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℂ) = some 4 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have root_slit {u : ℂ} (hn : ComplexFunctions.sqrt u ≠ 0)
      (hu : u ∈ Complex.slitPlane ∨ u = 0) : u ∈ Complex.slitPlane := by
    apply hu.resolve_right
    intro h
    exact hn (by simp [h, ComplexFunctions.sqrt])
  have H := source.self_of_nhds
  simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, Defined, eval, FieldInterpretation.complex, i2, im] at H
  obtain ⟨⟨ht, hq⟩, hn, hqn⟩ := H
  have ht' := root_slit hn ht
  have hq' := root_slit hqn hq
  have sq : ComplexFunctions.sqrt t ^ 2 = t := Complex.cpow_ofNat_inv_pow _ 2
  have fourth : ComplexFunctions.sqrt t ^ 4 = t ^ 2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq]
  have cv : ContinuousAt (fun u : ℂ => env "a" + env "b" * u ^ 2 + env "c" * u ^ 4) (ComplexFunctions.sqrt t) := by
    fun_prop
  have nearH := cv.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds
    (show env "a" + env "b" * ComplexFunctions.sqrt t ^ 2 + env "c" * ComplexFunctions.sqrt t ^ 4 ∈ Complex.slitPlane by
      rwa [sq, fourth]))
  constructor
  · intro i mem
    simp only [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution] at eq
      subst g
      simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, Defined, eval, FieldInterpretation.complex, i2, im] at hz ⊢
      exact hz.1.1
    · change ∀ᶠ u in 𝓝 (ComplexFunctions.sqrt t), _
      filter_upwards [nearH] with u hu
      simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, Defined, eval, FieldInterpretation.complex, i2]
      exact ⟨Or.inl hu, SymbolicDerivative.FnC.sqrt_ne_zero hu⟩
  · intro Φ deriv
    have slope := deriv (rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.integrals[0]) (by exact List.getElem_mem ..)
    simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, substitutedValueAt, eval, FieldInterpretation.complex, i2, i4, im, sq, fourth] at slope
    have rt := (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id t) ht').hasDerivAt
    have hh := (slope.comp t rt).const_mul (2:ℂ)
    refine ⟨?_, ?_⟩
    · simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, Defined]
    · convert hh using 1
      · funext z
        simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex]
      · simp [rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, eval, FieldInterpretation.complex, i2, im]
        field_simp [hn, hqn]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex :
    Toolkit.WeightedRecurrenceStep FieldInterpretation.complex rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, i2, FieldInterpretation.complex, Condition.Holds] at rel
  have hd := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, FieldInterpretation.complex, Condition.Holds] at hd
  have hc := gs rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions[3] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, FieldInterpretation.complex, Condition.Holds] at hc
  rcases hm : intValue? (env "m") with _|jm
  · simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm,hn,hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hp
  have hsum : intValue? (env "m"+env "p")=some (jm+jp) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,Toolkit.assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.complex,hm,hn,hp,hsum] at source ⊢
  have d0 : env "d" ≠ 0 := by
    intro h
    simp [h] at hd
  have c0 : env "c" ≠ 0 := by
    intro h
    simp [h] at hc
  have e0 : env "e"≠0 := by
    intro h
    rw [h] at rel
    simp [c0,d0] at rel
  have fac := Toolkit.quadratic_eq_mul_linear_of_root (env "a") (env "b") (env "c") (env "d") (env "e") z d0 e0 rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := Toolkit.zpow_add_with_base_ne_zero (env "d"+env "e"*z) jm jp (by grind) (fun h => (parts h).1)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex := Toolkit.rewriting_holds_of_weighted_recurrence rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi
