module

public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules001To022
public import OSR.Toolkit.PolynomialDegreeAtZero
import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsPolynomialCuts
import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsQuadraticLogReductionWithPrincipalValues
import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsWithPrincipalValuesByRotation

@[expose] public section

/-! # Leading coefficient on the written degree balance

The inner `Condition` in the written rules evaluates `q+2p+1`, where `q`
is the degree of the source polynomial. Its definedness implies that of the
leading coefficient. These charts retain the separate constant-power and
branch domains of the existing formulas.
-/
namespace OSR.Rubi.PolynomialDegreeBalance
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit.PolynomialDegreeAtZero

inductive Form where
  | log | atanh | atan

abbrev parent : Form → CalculusRule
  | .log => rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction
  | .atanh => rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction
  | .atan => rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction

noncomputable abbrev heads : List HeadSemantics := [isPolynomial, polynomialCoefficient, polynomialDegree]

abbrev balance : Condition := .eq
  (.app2 .add (.app2 .add (degree "Pq" "x") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)

abbrev coeffTest : Condition := .defined (leadingCoefficient "Pq" "x")

def atBalance (r : CalculusRule) : CalculusRule := {r with
  id := r.id ++ "AtWrittenDegreeBalance"
  conditions := r.conditions.dropLast ++ [balance] }

private theorem condition_imp {K : Type} {C : (String → K) → Condition → Prop} (form : Form)
    (env : String → K) (hc : ∀ s ∈ (atBalance (parent form)).conditions, C env s)
    (imp : C env balance → C env coeffTest) : ∀ s ∈ (parent form).conditions, C env s := by
  have hbase : (parent form).conditions = (parent form).conditions.dropLast ++ [coeffTest] := by
    cases form <;> rfl
  have hb : C env balance := hc _ (List.mem_append_right _ (List.mem_singleton_self _))
  intro s hs
  rw [hbase] at hs
  rcases List.mem_append.mp hs with hs | hs
  · exact hc _ (List.mem_append_left _ hs)
  · obtain rfl := List.mem_singleton.mp hs
    exact imp hb

private abbrev ComplexCondition (E : HeadInterpretation ℂ) := ConditionHoldsWithPrincipalValues
  (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
  PrincipalDomain.complex

private abbrev RealCondition (E : HeadInterpretation ℝ) := ConditionHoldsWithPowers
  (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)

private theorem complex_conditions (form : Form) (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex heads) (env : String → ℂ)
    (hc : ∀ s ∈ (atBalance (parent form)).conditions, ComplexCondition E env s) :
    ∀ s ∈ (parent form).conditions, ComplexCondition E env s :=
  condition_imp form env hc fun hb =>
    leading_coefficient_of_degree_principal (hE polynomialDegree (by simp [heads]) _ rfl)
      (hE polynomialCoefficient (by simp [heads]) _ rfl) hb.1.1.1

private theorem real_conditions (form : Form) (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real heads) (env : String → ℝ)
    (hc : ∀ s ∈ (atBalance (parent form)).conditions, RealCondition E env s) :
    ∀ s ∈ (parent form).conditions, RealCondition E env s :=
  condition_imp form env hc fun hb =>
    leading_coefficient_of_degree (hE polynomialDegree (by simp [heads]) _ rfl)
      (hE polynomialCoefficient (by simp [heads]) _ rfl) hb.1.1.1

/-- Transfer the existing branch and antiderivative proofs without changing
    either the source expression or the residual. -/
theorem holds_complex (form : Form) (h : (parent form).HoldsForAllExponentsWithHeads heads .complex) :
    (atBalance (parent form)).HoldsForAllExponentsWithHeads heads .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have old := h.2 E hE
  refine ⟨fun hn env hc t ht => old.1 hn env (complex_conditions form E hE env hc) t ht,
    fun env hc t ht e he => old.2.1 env (complex_conditions form E hE env hc) t ht e he, ?_⟩
  have hold := old.2.2
  cases form <;> exact fun env hc => hold env (complex_conditions _ E hE env hc)

theorem holds_real_atan : (atBalance (parent .atan)).HoldsForAllExponentsWithHeads heads .real := by
  have old := rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_real
  refine ⟨old.1, fun E hE => ?_⟩
  have proof := old.2 E hE
  exact fun env hc => proof env (real_conditions .atan E hE env hc)

end OSR.Rubi.PolynomialDegreeBalance

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower PolynomialDegreeBalance

/-- The degree in the written balance supplies the leading coefficient's domain. -/
def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance : CalculusRule :=
  { atBalance rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction with
    conditions := (atBalance rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:15" }

noncomputable def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads : List HeadSemantics := PolynomialDegreeBalance.heads

theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance_holds_complex :
    rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads .complex :=
  holds_complex .log rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_complex

/-- The degree in the written balance supplies the leading coefficient's domain. -/
def rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance : CalculusRule :=
  { atBalance rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction with
    conditions := (atBalance rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:16" }

noncomputable def rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads : List HeadSemantics := PolynomialDegreeBalance.heads

theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance_holds_complex :
    rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads .complex :=
  holds_complex .atanh rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_holds_complex

/-- The degree in the written balance supplies the leading coefficient's domain. -/
def rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance : CalculusRule :=
  { atBalance rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction with
    conditions := (atBalance rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:17" }

noncomputable def rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads : List HeadSemantics := PolynomialDegreeBalance.heads

theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance_holds_complex :
    rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads .complex :=
  holds_complex .atan rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_complex

theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance_holds_real :
    rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReductionAtWrittenDegreeBalance.heads .real :=
  holds_real_atan

end OSR.Rubi
