module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules017To021
public import OSR.Toolkit.MatchedPolynomialDegrees
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_03_04.ProofsPolynomialCuts
import OSR.Rubi.Chapter01.Section01_03_04.ProofsPolynomialDerivative
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! The degree equality inside the printed result implies all three degree and
coefficient guards, without any additional restriction on the polynomials. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Keep the selectors inside the printed result; add no degree or coefficient tests. -/
def rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted : CalculusRule := { rubi01_03_04Rule017PolynomialOverPolynomialReduction with
  id := "integration.rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m:17"
  conditions := [polynomialTest "Pm", polynomialTest "Qn", derivativeDegreeTest,
    .pred ⟨"osr1", "constant"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))))]) (.args [])] }

noncomputable def rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.heads : List HeadSemantics := rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads

theorem rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted_holds_complex :
    rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_03_04Rule017PolynomialOverPolynomialReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule017PolynomialOverPolynomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_04Rule017PolynomialOverPolynomialReduction_holds_complex

/-- Keep the selectors inside the printed result; add no degree or coefficient tests. -/
def rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted : CalculusRule := { rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction with
  id := "integration.rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m:18"
  conditions := [polynomialTest "Pm", polynomialTest "Qn", derivativeDegreeTest,
    .pred ⟨"osr1", "constant"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))))]) (.args []),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads

theorem rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted_holds_complex :
    rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_complex

theorem rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted_holds_real :
    rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads .real := by
  refine CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions
    (cs := rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction_holds_real

/-- Keep the selectors inside the printed result; add no degree or coefficient tests. -/
def rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted : CalculusRule := { rubi01_03_04Rule019PolynomialOverPolynomialReduction with
  id := "integration.rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m:19"
  conditions := [polynomialTest "Pm", polynomialTest "Qn", derivativeDegreeTest] }

noncomputable def rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.heads : List HeadSemantics := rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads

theorem rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted_holds_complex :
    rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_03_04Rule019PolynomialOverPolynomialReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted.heads, rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule019PolynomialOverPolynomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_04Rule019PolynomialOverPolynomialReduction_holds_complex

/-- Keep the selectors inside the printed result; add no degree or coefficient tests. -/
def rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted : CalculusRule := { rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction with
  id := "integration.rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m:20"
  conditions := [polynomialTest "Pm", polynomialTest "Qn", derivativeDegreeTest,
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads

theorem rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted_holds_complex :
    rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_complex

theorem rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted_holds_real :
    rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads .real := by
  refine CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions
    (cs := rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hG := degree_tests_imply_written_guards hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hG (.ne (writtenDegree "Qn") (.int 0)) (by simp)
      | exact hG (.ne (writtenLeading "Qn") (.int 0)) (by simp)
      | exact hG (.defined (writtenLeading "Pm")) (by simp)
      | apply hc; simp [rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted, polynomialTest, degreePolynomial]
  · exact rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction_holds_real

/-- `Pm = 1` and `Qn = x` satisfy the degree selector and give a zero remainder. -/
noncomputable def printedDegreeSample (𝕜 : Type) [NontriviallyNormedField 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (Heads.derivative.sym, Heads.derivativeMeaning), (Heads.constant.sym, Heads.constantMeaning)] with
    fn := fun n xs => if n = "Pm" then 1 else xs.headD 0
    fnDefined := fun _ _ => True }

def printedDegreeRules : List CalculusRule := [
  rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted,
  rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted,
  rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted,
  rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted]

private theorem printed_degree_sample_aux {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (hI : I.ext = printedDegreeSample 𝕜)
    (hPow : P.powDefined 1 1) (hNeg : I.toInt? (-1) = some (-1)) :
    ∀ r ∈ printedDegreeRules,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have hNatOne : natValue? (1 : 𝕜) = some 1 := by simpa using (OSR.Toolkit.natValue_cast (α := 𝕜) 1)
  have hOne : polynomialOfFunction (fun _ : 𝕜 => 1) = 1 := polynomialOfFunction_eq (by simp)
  have hX : polynomialOfFunction (fun v : 𝕜 => v) = Polynomial.X := polynomialOfFunction_eq (by simp)
  have hPolyOne : IsPolynomialFunction (⟨fun _ : 𝕜 => 1, fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨1, by simp⟩
  have hPolyX : IsPolynomialFunction (⟨fun v : 𝕜 => v, fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨Polynomial.X, by simp⟩
  intro r hr
  simp only [printedDegreeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [rubi01_03_04Rule017PolynomialOverPolynomialReductionAsPrinted, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReductionAsPrinted, rubi01_03_04Rule019PolynomialOverPolynomialReductionAsPrinted, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReductionAsPrinted,
      rubi01_03_04Rule017PolynomialOverPolynomialReduction, rubi01_03_04Rule018PolynomialTimesPolynomialPowerReduction, rubi01_03_04Rule019PolynomialOverPolynomialReduction, rubi01_03_04Rule020PolynomialTimesPolynomialPowerReduction,
      polynomialTest, degreePolynomial, derivativeDegreeTest, writtenLeading, writtenDegree,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
    read_rule <;>
    simp [hI, printedDegreeSample, isPolynomial, isPolynomialMeaning, polynomialDegree,
      polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning,
      Heads.derivative, Heads.derivativeMeaning, Heads.constant, Heads.constantMeaning,
      HeadInterpretation.ofList, lookupMeaning, hOne, hX, hPolyOne, hPolyX,
      hNatOne, hPow, hNeg, differentiableAt_id, Nat.cast_zero]

/-- A defined source at `x = 1`, `p = 1` with `Pm = 1` and `Qn = x`. -/
theorem printed_degree_rules_instance_real : ∀ r ∈ printedDegreeRules,
    let E := printedDegreeSample ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body :=
  printed_degree_sample_aux rfl (Or.inl (by norm_num)) (by simp [FieldInterpretation.withHeadInterpretation, toInt_neg_one])

/-- The same pair of polynomials gives a source on the complex slit-plane chart. -/
theorem printed_degree_rules_instance_complex : ∀ r ∈ printedDegreeRules,
    let E := printedDegreeSample ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body :=
  printed_degree_sample_aux rfl (Or.inl Complex.one_mem_slitPlane) (by simp [FieldInterpretation.withHeadInterpretation, toInt_neg_one])

end OSR.Rubi
