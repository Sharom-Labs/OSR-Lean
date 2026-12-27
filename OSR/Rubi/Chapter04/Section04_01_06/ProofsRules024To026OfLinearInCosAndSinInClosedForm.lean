module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.CosineSineSum
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.SamplePhasePi
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.ThinLogarithmCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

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

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule025LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_06Rule026LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCutsNondegenerate.heads])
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

end

end OSR.Rubi
