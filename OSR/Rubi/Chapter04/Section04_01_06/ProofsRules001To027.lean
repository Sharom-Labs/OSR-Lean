module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter04.Section04_01_06.Lemmas
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.CosineSineSum
import OSR.Rubi.Chapter04.Section04_01_06.ProofsRules028To052
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction with
    id := rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))))) (.int 0)] ++ [Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate.Holds .real := by
  apply Toolkit.not_holds_real_of_antiderivRec_result_undefined rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate rfl Section04_01_06.sampleWithANegativeTwo 0
  · intro j hj
    simp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real,nz]
  · intro Φ
    norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real,assignmentWithIntegralValues]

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.conditions[0]! ∈ rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate.conditions by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction])
  have he := guards Section04_01_06.conditionEIsNonzero (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate])
  have hg := guards Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate])
  normalise [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression] at g0 he hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "b"*env "B"+env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,FieldInterpretation.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,assignmentWithIntegralValues,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.integrals[0]!.2) (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction])
    normalise [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression] at prim
    have du := ((hasDerivAt_id' t).const_mul P).mul_const N⁻¹
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,assignmentWithIntegralValues, hg]
    convert deriv using 1
    dsimp [K,P,N,D] at *
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
    generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
    generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
    field_simp [g0,he,hD]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)]
  priority := 12905
  description := "RUBI 4.1.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#2"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result) (rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < n := by
    change (0 : ℝ) < env "n" at g1
    rw [en] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domn : n < 0 → (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negn8 : (n - 1) < 0 → (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "d" + (env "e" * t))))^2 + (FieldInterpretation.real.cos ((env "d" + (env "e" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedn7 := cast_succ_mul_zpow_succ (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at weightedn7
    push_cast at weightedn7
    rw [← en] at weightedn7
    have scaledn7 := zpow_succ_mul_self_eq (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at scaledn7
    have stepn8 : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^n = (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 1)*(((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t)))))) (n - 1) ok
    simp only [stepn8] at *
    generalize (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 2) = N7 at weightedn7 scaledn7 ⊢
    generalize (((env "a" + (env "b" * FieldInterpretation.real.cos ((env "d" + (env "e" * t))))) + (env "c" * FieldInterpretation.real.sin ((env "d" + (env "e" * t))))))^(n - 1) = N8 at weightedn7 scaledn7 ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "n") (.int 2))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 12816
  description := "RUBI 4.1.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#14"

/-- integration.rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)]
  priority := 13046
  description := "RUBI 4.1.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:5" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#5"

/-- integration.rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)]
  priority := 12906
  description := "RUBI 4.1.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:9" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#9"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Real.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "c") * Real.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℝ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) - env "c"^3*env "e"*P*S) * hP

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Complex.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "c") * Complex.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℂ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) - env "c"^3*env "e"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : (2 * env "n") + 1 ≠ 0 := by
    have h := hc2
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((env "c" * Real.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹) +
            ((env "n" + 1) * ((env "a" * ((2 * env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn2_2c (by linear_combination (1) * h0)
      field_simp
      linear_combination (env "b"^2*env "e"*Pm*((m : ℤ) : ℝ) +
          env "c"^2*env "e"*Pm*((m : ℤ) : ℝ)) * hP + (-env "e"*Pm*((m : ℤ) : ℝ)) * hr0

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : (2 * env "n") + 1 ≠ 0 := by
    have h := hc2
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((env "c" * Complex.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹) +
            ((env "n" + 1) * ((env "a" * ((2 * env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : (2 * ((m : ℤ) : ℂ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      have hdn0 : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn2_2c (by linear_combination (1) * h0)
      field_simp
      linear_combination (env "b"^2*env "e"*Pm*((m : ℤ) : ℂ) +
          env "c"^2*env "e"*Pm*((m : ℤ) : ℂ)) * hP + (-env "e"*Pm*((m : ℤ) : ℂ)) * hr0

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one] at h hn0 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "n" * (env "a") ^ 2) +
        ((env "n" + (-1)) * ((env "b") ^ 2 + (env "c") ^ 2))) +
        (((env "a" * env "b") * ((2 * env "n") + (-1))) * Real.cos ((env "d" + (env "e" * t))))) +
        (((env "a" * env "c") * ((2 * env "n") + (-1))) * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((-1) *
            ((env "c" * Real.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Real.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m - 1)) *
            ((env "e" * env "n"))⁻¹) + (1 * (env "n")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "e" * env "n"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn2_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn2_1c
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "e"*Pm*((m : ℤ) : ℝ) + env "b"^2*env "e"*Pm -
          env "c"^2*env "e"*Pm*((m : ℤ) : ℝ) + env "c"^2*env "e"*Pm) * hP

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1,
        Toolkit.intValue_complex_neg_one] at h hn0 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "n" * (env "a") ^ 2) +
        ((env "n" + (-1)) * ((env "b") ^ 2 + (env "c") ^ 2))) +
        (((env "a" * env "b") * ((2 * env "n") + (-1))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((env "a" * env "c") * ((2 * env "n") + (-1))) *
        Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((-1) *
            ((env "c" * Complex.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Complex.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m - 1)) *
            ((env "e" * env "n"))⁻¹) + (1 * (env "n")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "e" * env "n"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn2_1c : ((m : ℤ) : ℂ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn2_1c
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "e"*Pm*((m : ℤ) : ℂ) + env "b"^2*env "e"*Pm -
          env "c"^2*env "e"*Pm*((m : ℤ) : ℂ) + env "c"^2*env "e"*Pm) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #14: raising `n` by 1. -/
theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.6 #5: raising `n` by 1. -/
theorem rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hb1.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.6 #9: lowering `n` by 2. -/
theorem rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd2.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W3 at *
  have hsc3 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.6 #2: lowering `n` by 1. -/
theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.body rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.result rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := 3 * 2⁻¹)
      (r := I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H7 ⊢
  have hn1 : a ^ 2 - b ^ 2 - c ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) 2 ≠ 0 := by
    rw [show e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
        (d + e * x)) 2 = e * I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
        (a ^ 2 - b ^ 2 - c ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))) (hn1)
  refine ⟨hr1, ⟨⟨⟨hr1, hn2⟩, H1⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (((-1) * 2 * b ^ 2 - c ^ 2) / (I.root (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq (d + e * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((1) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a ^ 2 - b ^ 2 - c ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((b ^ 2) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2)))
      (L.fn.cos_sq_eq (d + e * x)) ?_
  have hx1 : I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 ≠ 0 := (L.root_ne_zero hr1
      (L.pow.ne_zero _ _ H6))
  have hx2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize I.root (a + b * X1 + c * X2) 2 = X3 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = d = 0`, `b = c = e = B = 1`, `C = -1`, with `A` as given. -/
def Section04_01_06.sampleWithPhasePi {𝕜 : Type} [NontriviallyNormedField 𝕜] (A : 𝕜) (s : String) : 𝕜 :=
  if s = "A" then A else if s = "C" then -1 else if s = "a" ∨ s = "d" then 0 else 1

theorem Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real : ∀ᶠ v : ℝ in 𝓝 Real.pi, Real.cos v + Real.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℝ => Real.cos v + Real.sin v) Real.pi).eventually_ne (by simp)

theorem Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex : ∀ᶠ v : ℂ in 𝓝 (Real.pi : ℂ), Complex.cos v + Complex.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.cos v + Complex.sin v) (Real.pi : ℂ)).eventually_ne
    (by simp)

/-- A multiple of `ln(cos x + sin x)` jumps at `x = π`, where `cos x + sin x = -1`. -/
theorem Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (Real.pi : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v)) (Real.pi : ℂ) := by
  intro h
  have hs := (Complex.hasStrictDerivAt_cos (Real.pi : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (Real.pi : ℂ))
  refine Section01_01_01_01.not_continuousAt_log_of_neg_real_value hs (by simp) (by simp) (by simp) ?_
  refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
  simp only [Pi.sub_apply, add_sub_cancel_left]
  field_simp

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 0, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (Section04_01_06.sampleWithPhasePi 0) Real.pi ?_ (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = 1, C = -1, A = 0, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (Section04_01_06.sampleWithPhasePi 0) Real.pi ?_ (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = B = 1, A = 0, x = π, cos x + sin x = -1, so the logarithm
has no value. -/
theorem rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (Section04_01_06.sampleWithPhasePi 0) Real.pi ?_ (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 1, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.Holds .real := by
  intro h
  have h1 := (h (Section04_01_06.sampleWithPhasePi 1) (by
    norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real])
    Real.pi (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real.mono fun v hv => by
      simpa [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv)).2
    (fun _ v => -1 * v) (fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      refine ((hasDerivAt_id' Real.pi).const_mul (-1)).congr_deriv ?_
      dsimp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction]
      norm_num [Section04_01_06.sampleWithPhasePi, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real])
  have h2 := h1.1.self_of_nhds
  norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] at h2

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h (Section04_01_06.sampleWithPhasePi 0) (by
    norm_num [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex.mono fun v hv => by
      simpa [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi (k := 1) (f := fun _ => 0) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = 1, C = -1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h (Section04_01_06.sampleWithPhasePi 0) (by
    norm_num [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex.mono fun v hv => by
      simpa [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi (k := 2⁻¹) (f := fun v => -v * 2⁻¹) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = B = 1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h (Section04_01_06.sampleWithPhasePi 0) (by
    norm_num [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex.mono fun v hv => by
      simpa [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi (k := 2⁻¹) (f := fun v => v * 2⁻¹) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPhasePi, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 1, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.Holds .complex := by
  intro h
  have h1 := ((h (Section04_01_06.sampleWithPhasePi 1) (by
    norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex.mono fun v hv => by
      simpa [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2
    (fun _ v => -1 * v) (fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      refine ((hasDerivAt_id' (Real.pi : ℂ)).const_mul (-1)).congr_deriv ?_
      dsimp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction]
      norm_num [Section04_01_06.sampleWithPhasePi, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex])).2.continuousAt
  refine Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi (k := 1) (f := fun v => -v) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, Section04_01_06.sampleWithPhasePi, eval, assignmentWithIntegralValues, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = 5`, `b = 3`, `c = 4`, `d = 0`, `e = 1`. -/
def Section04_01_06.sampleWithPythagoreanTriple {𝕜 : Type} [NontriviallyNormedField 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 5 else if s = "b" then 3 else if s = "c" then 4 else if s = "d" then 0 else 1

theorem Section04_01_06.real_cos_arccos_three_fifths : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

theorem Section04_01_06.real_sin_arccos_three_fifths : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem Section04_01_06.complex_cos_arccos_three_fifths : Complex.cos (Real.arccos (3 / 5) : ℝ) = 3 / 5 := by
  rw [← Complex.ofReal_cos, real_cos_arccos_three_fifths]; norm_num

theorem Section04_01_06.complex_sin_arccos_three_fifths : Complex.sin (Real.arccos (3 / 5) : ℝ) = 4 / 5 := by
  rw [← Complex.ofReal_sin, real_sin_arccos_three_fifths]; norm_num

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.Holds .real := by
  have h0 : ∀ᶠ v : ℝ in 𝓝 (Real.arccos (3 / 5)), 5 + 3 * Real.cos v + 4 * Real.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℝ => 5 + 3 * Real.cos v + 4 * Real.sin v) _).eventually_ne
      (by rw [Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths]; norm_num)
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple (Real.arccos (3 / 5)) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths]

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.Holds .complex := by
  have h0 : ∀ᶠ v : ℂ in 𝓝 ((Real.arccos (3 / 5) : ℝ) : ℂ), 5 + 3 * Complex.cos v + 4 * Complex.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℂ => 5 + 3 * Complex.cos v + 4 * Complex.sin v) _).eventually_ne
      (by rw [Section04_01_06.complex_cos_arccos_three_fifths, Section04_01_06.complex_sin_arccos_three_fifths]; norm_num)
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple ((Real.arccos (3 / 5) : ℝ) : ℂ) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]
  · simpa [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · norm_num [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      Section04_01_06.complex_cos_arccos_three_fifths, Section04_01_06.complex_sin_arccos_three_fifths, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5) + π, the integrand is √0 = 0,
but the result divides by it. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple (Real.arccos (3 / 5) + Real.pi) ?_ (.of_forall fun v => ?_) ?_
  · norm_num [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · have h : 0 ≤ 5 + 3 * Real.cos v + 4 * Real.sin v := by
      nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (4 * Real.cos v - 3 * Real.sin v)]
    simpa [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using h
  · norm_num [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths,
      Real.cos_add_pi, Real.sin_add_pi]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `a + b cos θ + c sin θ` is off the branch cut at `t`, and not `0`, where its root has a value near `t`. -/
theorem Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually {a b c d e t : ℂ} (hb : b ≠ 0) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ∈ Complex.slitPlane ∨
      a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) = 0) :
    a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane :=
  (hasNonzeroDerivativeNear_cosine_add_sine (E := HeadInterpretation.none) (b := a) (a := b) (c := c) (d := d) (.inl hb) he).mem_slitPlane_of_sqrt_defined
    (.of_forall fun v => by
      change DifferentiableAt ℂ (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) v
      fun_prop) h

/-- A root off the branch cut is not `0`. -/
theorem Section04_01_06.sqrt_ne_zero_of_mem_slitPlane {u : ℂ} (h : u ∈ Complex.slitPlane) : ComplexFunctions.sqrt u ≠ 0 := by
  have h1 := InterpretationLaws.complex.root_ne_zero (u := u) (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h)
    (Complex.slitPlane_ne_zero h)
  simpa [FieldInterpretation.complex] using h1

/-- Over ℂ the integrand has no value near a zero of `a + b cos θ + c sin θ`, so the result has one. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, -eventually_and] at hc hF ⊢
  obtain ⟨h1, -, b0, e0, c0⟩ := hc
  have h2 := hF.eventually_nhds.mono fun v hv => Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hv
  refine ⟨h2.mono fun v hv => ⟨.inl hv, e0, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hv⟩, ?_⟩
  have h3 := h2.self_of_nhds
  have h4 := Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (b := env "b") (c := env "c") (d := env "d") (t := t)
    InterpretationLaws.complex InverseFunctionDerivativeLaws.complex e0 (by linear_combination h1)
    (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h3) (Complex.slitPlane_ne_zero h3)
  simp only [FieldInterpretation.complex] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

/-- Where `b² + c² = 0`, `T = b cos θ + c sin θ` is not `0`, and `b T'/(c e) = T`. -/
theorem Section04_01_06.hasDerivAt_isotropic_cosine_add_sine {b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0) :
    b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 ∧
      HasDerivAt (fun v => b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v))
        ((b * (e⁻¹ * c⁻¹))⁻¹ * (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))) t := by
  have h1 := Complex.sin_sq_add_cos_sq (d + e * t)
  refine ⟨fun h2 => pow_ne_zero 2 b0 ?_, ?_⟩
  · linear_combination (b * Complex.cos (d + e * t) - c * Complex.sin (d + e * t)) * h2 - b ^ 2 * h1 +
      Complex.sin (d + e * t) ^ 2 * h
  · have h3 := hasDerivAt_cosine_add_sine (a := 0) (b := b) (c := c) (d := d) (e := e) (t := t) TrigAndExpLaws.complex
    simp only [zero_add] at h3
    refine h3.congr_deriv ?_
    change e * (c * Complex.cos (d + e * t) + -1 * b * Complex.sin (d + e * t)) = _
    field_simp
    linear_combination -Complex.sin (d + e * t) * h

/-- The residual integrand of `rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution` and `rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution` has a value around `T(t)`. -/
theorem Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine {a b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0)
    (hs : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane) :
    ∀ᶠ u in 𝓝 (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t)), a + u ∈ Complex.slitPlane ∧ u ≠ 0 := by
  refine ((by fun_prop : ContinuousAt (fun u : ℂ => a + u) _).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds ?_)).and (eventually_ne_nhds (hasDerivAt_isotropic_cosine_add_sine h b0 c0 e0).1)
  simpa only [add_assoc] using hs

/-- Where the root has a value near `t`, `a + T(t)` is off the branch cut, so the residual integrand has a
value around `T(t)`. -/
theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution_holds_complex_integer_exponents : rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAt, assignmentWithSubstitutedIntegralValues, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 (Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hF)).mono fun u hu => ⟨.inl hu.1, hu.2⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  rw [← add_assoc]
  field_simp

theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution_holds_complex_integer_exponents : rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAt, assignmentWithSubstitutedIntegralValues, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  have hs := Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 (hF.mono fun v hv => hv.1)
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 hs).mono fun u hu => ⟨.inl hu.1, hu.2, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hu.1⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  have h3 := Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hs
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, K.pow_neg_one, K.pow_two, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 (Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hF)).mono fun u hu => ⟨.inl hu.1, .inl hu.2⟩,
    fun Φ hΦ => ⟨.inl ⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, K.pow_neg_one, K.pow_two, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  have hs := Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 (hF.mono fun v hv => hv.1)
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 hs).mono fun u hu => ⟨.inl hu.1, .inl ⟨hu.2, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hu.1⟩⟩,
    fun Φ hΦ => ⟨.inl ⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  have h3 := Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hs
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨h1, -, b0, e0, c0⟩ := hc
  have h2 := hF.eventually_nhds.mono fun v hv => Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hv
  refine ⟨h2.mono fun v hv => ⟨.inl hv, .inl ⟨e0, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hv⟩⟩, ?_⟩
  have h3 := h2.self_of_nhds
  have h4 := Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (b := env "b") (c := env "c") (d := env "d") (t := t)
    InterpretationLaws.complex InverseFunctionDerivativeLaws.complex e0 (by linear_combination h1)
    (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h3) (Complex.slitPlane_ne_zero h3)
  simp only [FieldInterpretation.complex] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The branch cut of `ln(a + b cos θ + c sin θ)` is thin. -/
theorem Section04_01_06.branchCutsAreThin_ln_cosine_add_sine {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} (hb : .ne (.var "b") (.int 0) ∈ cs) (he : .ne (.var "e") (.int 0) ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))] :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have b0 : env "b" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ hb
    have e0 : env "e" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ he
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨.of_forall fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), ?_⟩
    have h := hasNonzeroDerivativeNear_cosine_add_sine (E := E) (b := env "a") (a := env "b") (c := env "c") (d := env "d") (t := t) (.inl b0) e0
    refine h.congr (fun v => ?_)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp [exprValue]

/-- `rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected : CalculusRule := {rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected` uses. -/
def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected.heads : List HeadSemantics := []

/-- `rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected.heads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormCorrected, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := env "B") (C := env "C") L.fn (IsLogarithmOn.real_ln_abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).cos (env "d" + env "e" * t) +
      env "c" * (FieldInterpretation.real.withHeadInterpretation E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, abs_defined_real, ln_defined_abs_real] using hv

theorem rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => Section04_01_06.branchCutsAreThin_ln_cosine_add_sine (by simp [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm]) (by simp [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm])) fun E _ env hc t hF => ?_
  simp only [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := env "B") (C := env "C") L.fn (IsLogarithmOn.complex_away_from_log_cut E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (complexAwayFromLogCut E).cos (env "d" + env "e" * t) +
      env "c" * (complexAwayFromLogCut E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected : CalculusRule := {rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected` uses. -/
def rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected.heads : List HeadSemantics := []

/-- `rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected.heads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormCorrected, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := 0) (C := env "C") L.fn (IsLogarithmOn.real_ln_abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).cos (env "d" + env "e" * t) +
      env "c" * (FieldInterpretation.real.withHeadInterpretation E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, abs_defined_real, ln_defined_abs_real] using hv

theorem rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => Section04_01_06.branchCutsAreThin_ln_cosine_add_sine (by simp [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm]) (by simp [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm])) fun E _ env hc t hF => ?_
  simp only [rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := 0) (C := env "C") L.fn (IsLogarithmOn.complex_away_from_log_cut E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (complexAwayFromLogCut E).cos (env "d" + env "e" * t) +
      env "c" * (complexAwayFromLogCut E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected : CalculusRule := {rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "B")) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected` uses. -/
def rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected.heads : List HeadSemantics := []

/-- `rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected.heads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormCorrected, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := env "B") (C := 0) L.fn (IsLogarithmOn.real_ln_abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).cos (env "d" + env "e" * t) +
      env "c" * (FieldInterpretation.real.withHeadInterpretation E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, abs_defined_real, ln_defined_abs_real] using hv

theorem rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => Section04_01_06.branchCutsAreThin_ln_cosine_add_sine (by simp [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm]) (by simp [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm])) fun E _ env hc t hF => ?_
  simp only [rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  refine ⟨_, _, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") (B := env "B") (C := 0) L.fn (IsLogarithmOn.complex_away_from_log_cut E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (complexAwayFromLogCut E).cos (env "d" + env "e" * t) +
      env "c" * (complexAwayFromLogCut E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected : CalculusRule := {rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction with
  id := rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))))) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.var "I1")))}

/-- The heads `rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected` uses. -/
def rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected.heads : List HeadSemantics := []

/-- `rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction with
  id := rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected.heads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected.heads], fun E _ env hc t hF => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  replace hc := L.allConditionsHold_of_conditions hc
  refine L.recurrence_one_at (hF.eventually_nhds.mono fun s hs => ?_)
  replace hs := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hs.self_of_nhds
  simp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionCorrected, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction] at hc hs ⊢
  read_rule at hc hs ⊢
  obtain ⟨N0, -, -, e0, -⟩ := hc
  refine ⟨_, fun _ => _, _, fun v z => rfl, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") L.fn (IsLogarithmOn.real_ln_abs E) N0 e0 (by simpa using hs),
    hasDerivAt_const _ _, by simpa using hs, by simpa [N0, e0, abs_defined_real, ln_defined_abs_real] using hs, by ring⟩

theorem rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_one_integral_near_point (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => Section04_01_06.branchCutsAreThin_ln_cosine_add_sine (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction]) (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction])) fun E _ env hc t hF => ?_
  replace hF := hF.self_of_nhds
  simp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, -, -, e0, -⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  exact ⟨_, fun _ => _, _, fun v z => rfl, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") L.fn (IsLogarithmOn.complex_away_from_log_cut E) N0 e0 hF.2,
    hasDerivAt_const _ _, hF.1, ⟨⟨N0, hF.2, mul_ne_zero e0 N0⟩, N0⟩, by ring⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm` with a change: the zeros of c cos θ - b sin θ are left out (`excluded`). Without it: the
integrand has a value where a = b cos θ + c sin θ, but the result divides by 0 there. -/
def rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate : CalculusRule := {rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
  excluded := [(.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate` uses. -/
def rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads : List HeadSemantics := []

/-- `rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm` with a change: the zeros of a + b cos θ + c sin θ are left out (`excluded`). Without it: over
ℝ the integrand is 0 there, but the result divides by it. -/
def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule := {rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
  excluded := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate` uses. -/
def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.allConditionsHold_of_conditions hc
  simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  refine (Section04_01_06.cosine_sub_sine_zeros_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (fun h => pow_ne_zero 2 a0 ?_)).mono fun v hv =>
    ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; simpa [exprValue] using hv⟩
  linear_combination ha + h

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.allConditionsHold_of_conditions hc
  simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  exact (Section04_01_06.cosine_add_sine_zeros_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (by linear_combination ha) a0).mono fun v hv =>
    ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; simpa [exprValue] using hv⟩

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (L : InterpretationLaws I P) : AntiderivativeHoldsForAllExponents I P "x" rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.conditions
    (undefinedAtZerosOf rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded) rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
  replace hc := L.allConditionsHold_of_conditions hc
  have hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.body ∧
      ∀ e ∈ rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.excluded, exprValue I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section04_01_06.hasDerivAt_antiderivative_of_inv_cosine_sine (a := env "a") L.fn e0 c0 (by linear_combination ha) (by simpa using hF.self_of_nhds.1)
    hF.self_of_nhds.2) ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule; simp
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule; exact mul_ne_zero (mul_ne_zero c0 e0) hv.2
  · simp only [rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedForm]; read_rule

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) : AntiderivativeHoldsForAllExponents I P "x" rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.conditions
    (undefinedAtZerosOf rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded) rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
  replace hc := L.allConditionsHold_of_conditions hc
  have hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body ∧
      ∀ e ∈ rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded, exprValue I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (d := env "d") L ic e0 (by linear_combination ha) hF.self_of_nhds.1 hF.self_of_nhds.2)
    ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule; exact ⟨hv.1, mul_ne_zero e0 (L.root_ne_zero hv.1 hv.2)⟩
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule003OneOverLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩⟩

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)⟩⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule002PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule002PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule005PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule005PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule009PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule009PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents
