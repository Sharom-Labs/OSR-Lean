module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_01_06.Lemmas
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.CosineSineSum
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.SamplePhasePi
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.ThinLogarithmCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedResults

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => Section04_01_06.branchCutsAreThin_ln_cosine_add_sine (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction]) (by simp [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction])) fun E _ env hc t hF => ?_
  replace hF := hF.self_of_nhds
  simp only [rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReductionAwayFromBranchCutsNondegenerate, rubi04_01_06Rule027LinearInCosAndSinOverLinearInCosAndSinReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, -, -, e0, -⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  exact ⟨_, fun _ => _, _, fun v z => rfl, Section04_01_06.hasDerivAt_log_cosine_sine_antiderivative (A := env "A") L.fn (IsLogarithmOn.complex_away_from_log_cut E) N0 e0 hF.2,
    hasDerivAt_const _ _, hF.1, ⟨⟨N0, hF.2, mul_ne_zero e0 N0⟩, N0⟩, by ring⟩

end

end OSR.Rubi
