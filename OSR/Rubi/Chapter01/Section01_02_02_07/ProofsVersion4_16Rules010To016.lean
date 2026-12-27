module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules005To022AndUnreleasedRules033To034AndVersion4_16Rules009To016
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_real_integer_exponents : rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.body (rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.integrals[0]!).2 (rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[0]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  have g1 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[1]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  have g2 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[2]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  normalise [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 g2 source ⊢
  let a := env "a"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let A := env "A"
  let B := env "B"
  let Q (x:ℝ) := a+c*x^4
  let S := √(Q t)
  let u := t*S⁻¹
  let D := d+e*t^2
  let P (y:ℝ) := d+2*a*e*y^2
  have pq : 0<Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have sn : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2=Q t := Real.sq_sqrt pq.le
  have nzD : D≠0 := source.2.1.self_of_nhds
  have nz : d≠0 := by
    intro hz; apply g0
    change env "d"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination -g1
  have nzA : a≠0 := by
    intro hz; apply g0
    change env "a"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination g1
  have rel : c*d^2 = a*e^2 := by dsimp [a,c,d,e]; linear_combination g1
  have relB : B*d = -A*e := by dsimp [A,B,d,e]; linear_combination g2
  have phi : d*P u*S^2 = a*D^2 := by
    dsimp [P,u,D]; field_simp [sn]
    rw [ss]; dsimp [Q]; linear_combination t^4*rel
  have pn : P u≠0 := by intro z; rw [z,mul_zero,zero_mul] at phi; exact mul_ne_zero nzA (pow_ne_zero _ nzD) phi.symm
  have nearD := Toolkit.eventually_ne_zero_of_continuousAt (f:=P) (t:=u) (by dsimp [P]; fun_prop) pn
  have dq := (((hasDerivAt_id t).pow 4).const_mul c).const_add a
  have ds := dq.sqrt pq.ne'
  have du := (hasDerivAt_id t).mul (ds.inv sn)
  refine ⟨?_,?_,_,du,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · exact nearD
  · change (A+B*t^2)*(S⁻¹*D⁻¹) = A*(P u)⁻¹ * _
    generalize hy : P u = y at pn phi ⊢
    dsimp only [id] at *
    change _ = A*y⁻¹*(1*S⁻¹ + t*(-(c*(4*t^(4-1)*1)/(2*S))/S^2))
    field_simp [sn,nzD,pn]
    dsimp only [D,Q] at *
    clear * - ss rel relB phi nzD nz nzA
    grobner


/-- Instance: `a=c=d=e=A=1`, `B=-1`, and `x=0`. -/
theorem rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_complex_integer_exponents : rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.Holds .complex := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.body (rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.integrals[0]!).2 (rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[0]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  have g1 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[1]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  have g2 := guards _ (show rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions[2]! ∈ rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution.conditions by simp [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution])
  normalise [rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_four] at g0 g1 g2 source ⊢
  let a := env "a"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let A := env "A"
  let B := env "B"
  let Q (x:ℂ) := a+c*x^4
  let S := ComplexFunctions.sqrt (Q t)
  let u := t*S⁻¹
  let D := d+e*t^2
  let P (y:ℂ) := d+2*a*e*y^2
  have pq : Q t ∈ Complex.slitPlane := source.1.self_of_nhds.resolve_right (by
    intro hz
    exact source.2.2.self_of_nhds (by simp [Q, hz, ComplexFunctions.sqrt]))
  have ss : S^2 = Q t := Toolkit.complex_sqrt_sq _
  have sn : S ≠ 0 := fun h => Complex.slitPlane_ne_zero pq (by rw [← ss, h, zero_pow two_ne_zero])
  have nzD : D≠0 := source.2.1.self_of_nhds
  have nz : d≠0 := by
    intro hz; apply g0
    change env "d"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination -g1
  have nzA : a≠0 := by
    intro hz; apply g0
    change env "a"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination g1
  have rel : c*d^2 = a*e^2 := by dsimp [a,c,d,e]; linear_combination g1
  have relB : B*d = -A*e := by dsimp [A,B,d,e]; linear_combination g2
  have phi : d*P u*S^2 = a*D^2 := by
    dsimp [P,u,D]; field_simp [sn]
    rw [ss]; dsimp [Q]; linear_combination t^4*rel
  have pn : P u≠0 := by intro z; rw [z,mul_zero,zero_mul] at phi; exact mul_ne_zero nzA (pow_ne_zero _ nzD) phi.symm
  have nearD := (show ContinuousAt P u by dsimp [P]; fun_prop).eventually_ne pn
  have ds := (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp
    ((((hasStrictDerivAt_id t).pow 4).const_mul c).const_add a) pq).hasDerivAt
  have du := (hasDerivAt_id t).mul (ds.inv sn)
  refine ⟨?_,?_,_,du,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · exact nearD
  · change (A+B*t^2)*(S⁻¹*D⁻¹) = A*(P u)⁻¹ * _
    generalize hy : P u = y at pn phi ⊢
    dsimp only [id] at *
    change _ = A*y⁻¹*(1*S⁻¹ + t*(-(c*(4*t^(4-1)*1)/(2*S))/S^2))
    field_simp [sn,nzD,pn]
    dsimp only [D,Q] at *
    clear * - ss rel relB phi nzD nz nzA
    grobner

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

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
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.7 #15: splitting into two integrals. -/
theorem rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions
      rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body
        rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result
      rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn5 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : c * d ^ 2 + -(a * e ^ 2) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz3
  grind

theorem rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real
  :=
  rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
