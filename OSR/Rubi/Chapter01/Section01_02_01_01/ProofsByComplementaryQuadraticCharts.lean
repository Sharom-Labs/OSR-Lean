module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsQuadraticGaussOnOppositeRootCharts
public import OSR.Toolkit.RepeatedRootQuadraticPrimitive
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Gauss charts at either root, and the repeated-root primitive

For distinct roots the paired charts have complementary shifted-power
bases. At least one is off the varying cut at each point. A repeated
root instead uses the logarithmic derivative of the original quadratic
power; no split powers or Gauss parameter are needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open QuadraticGaussOppositeCharts (v z add mul quadraticExpr disc discTest orderTest nonzeroLead)

/-- The principal stationary root with the corresponding local Gauss chart. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart : CalculusRule :=
  { rubi01_02_01_01Rule024QuadraticPowerClosedForm with
    id := rubi01_02_01_01Rule024QuadraticPowerClosedForm.id ++ "OnPrincipalRootChart"
    conditions := QuadraticGaussOppositeCharts.tests
    result := QuadraticGaussOppositeCharts.result false
    offCutComplex := [QuadraticGaussOppositeCharts.cut false] }

/-- The opposite stationary root gives the complementary local Gauss chart. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart : CalculusRule :=
  { rubi01_02_01_01Rule024QuadraticPowerClosedForm with
    id := rubi01_02_01_01Rule024QuadraticPowerClosedForm.id ++ "OnOppositeRootChart"
    conditions := QuadraticGaussOppositeCharts.tests
    result := QuadraticGaussOppositeCharts.result true
    offCutComplex := [QuadraticGaussOppositeCharts.cut true] }

def rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads

def rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart_holds_complex :
    rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart.heads .complex :=
  QuadraticGaussOppositeCharts.chart_holds false

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart_holds_complex :
    rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart.heads .complex :=
  QuadraticGaussOppositeCharts.chart_holds true

abbrev divisor := RepeatedRootPrimitive.divisor (v "p")
abbrev repeatedPrimitive := mul (mul RepeatedRootPrimitive.dq (quadraticExpr.pow (v "p"))) (divisor.pow (z (-1)))

/-- Use `Q' Q^p / (2 c (2 p + 1))` when the discriminant vanishes. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot : CalculusRule :=
  { rubi01_02_01_01Rule024QuadraticPowerClosedForm with
    id := rubi01_02_01_01Rule024QuadraticPowerClosedForm.id ++ "AtRepeatedQuadraticRoot"
    conditions := [.eq disc (z 0), .ne divisor (z 0)]
    result := repeatedPrimitive
    offCutReal := [], offCutComplex := [], excluded := [] }

private theorem repeated_root_sound {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot.conditions rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot.body rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot.result := by
  intro env hc t ht
  have h := L.allConditionsHold_of_conditions hc
  simp only [rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, disc, divisor, QuadraticGaussOppositeCharts.a, QuadraticGaussOppositeCharts.b,
    QuadraticGaussOppositeCharts.c,
    QuadraticGaussOppositeCharts.powE, RepeatedRootPrimitive.divisor, RepeatedRootPrimitive.twiceOrderPlusOne,
    mul, add, v, z] at h
  read_rule at h
  let Q (x : 𝕜) := env "a"+env "b"*x+env "c"*x^2
  let J := 2*env "c"*(2*env "p"+1)
  have hd : env "b"^2 = 4*env "a"*env "c" := by linear_combination h.1
  have hJ : J ≠ 0 := h.2
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (Q x) (env "p") := by
    filter_upwards [ht] with x hx
    have hh := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hx
    simp only [rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, rubi01_02_01_01Rule024QuadraticPowerClosedForm] at hh
    read_rule at hh
    exact hh
  simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  refine ⟨?_, ?_⟩
  · filter_upwards [hQ] with w hw
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp only [rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, repeatedPrimitive, quadraticExpr, divisor, RepeatedRootPrimitive.dq,
      RepeatedRootPrimitive.divisor, RepeatedRootPrimitive.twiceOrderPlusOne]
    read_rule
    exact ⟨hw, hJ⟩
  · have D := (RepeatedRootPrimitive.primitive_numerator_derivative L hd hQ.self_of_nhds).mul_const J⁻¹
    simp only [rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, rubi01_02_01_01Rule024QuadraticPowerClosedForm, repeatedPrimitive, quadraticExpr,
      divisor, RepeatedRootPrimitive.dq, RepeatedRootPrimitive.divisor, RepeatedRootPrimitive.twiceOrderPlusOne]
    read_rule
    exact D.congr_deriv (by change (J * P.pow (Q t) (env "p")) * J⁻¹ = _; field_simp; simp [Q, mul_comm (env "c")])

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot_holds_real : rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (repeated_root_sound InterpretationLaws.real)

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot_holds_complex : rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (repeated_root_sound InterpretationLaws.complex)


namespace QuadraticCoverage

local notation "I" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "P" E => PowerExtension.complexWithHeads E
local notation "D" => PrincipalDomain.complex

private def sample (s : String) : ℂ :=
  if s = "a" then 2 else if s = "b" then 3 else if s = "p" then 1/5 else 1

private theorem not_integer {n : ℕ} (hn : 0 < n) (h5 : n < 5) (j : ℤ) :
    (n : ℂ) / 5 ≠ j := by
  intro h
  have h' : (n : ℂ) = (j : ℂ) * 5 := (div_eq_iff (by norm_num)).1 h
  have h'' : (n : ℤ) = j * 5 := by exact_mod_cast h'
  omega

/-- From either distinct-root chart, keep the same condition and proof domain
    while changing only the record's identity. -/
private theorem cover (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).CoversAt rubi01_02_01_01Rule024QuadraticPowerClosedForm [rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart, rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart, rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot] := by
  open QuadraticGaussOppositeCharts in
  intro env t ht
  have ho := ht.1 orderTest (by simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, orderTest, p, mul, v, z])
  have hc := ht.1 nonzeroLead (by simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, nonzeroLead, c, v, z])
  by_cases hz : evalWithPowers (I E) (P E) env disc = 0
  · refine ⟨rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, by simp, ?_, ht.2⟩
    intro cond hcond
    simp only [rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl
    · exact ⟨by simp [b, v, HasValueOffCuts, evalWithPowers], trivial, by simpa [z, evalWithPowers] using hz⟩
    · have hp : ¬ ∃ j : ℤ, 4*env "p" = j := by
        simpa [CoverageReading.complex, orderTest, p, v, z, mul, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using ho.2
      have hC : env "c" ≠ 0 := by
        simpa [CoverageReading.complex, nonzeroLead, c, v, z, evalWithPowers] using hc.2.2
      have hP : 2*env "p"+1 ≠ 0 := by
        intro h
        apply hp
        refine ⟨-2, ?_⟩
        push_cast
        linear_combination 2*h
      exact ⟨by simp [HasValueOffCuts], trivial,
        by simpa [divisor, RepeatedRootPrimitive.divisor, RepeatedRootPrimitive.twiceOrderPlusOne, mul, add, v, z, evalWithPowers]
          using mul_ne_zero (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) hC) hP⟩
  · have hw : (CoverageReading.complex E).SourceAt asPrinted env t := by
      refine ⟨?_, ht.2⟩
      intro cond hcond
      simp only [asPrinted, List.mem_cons, List.not_mem_nil, or_false] at hcond
      rcases hcond with rfl | rfl
      · exact ⟨by simp [b, v, HasValueOffCuts, evalWithPowers], trivial, by simpa [z, evalWithPowers] using hz⟩
      · exact ho
    obtain ⟨r, hr, happ⟩ := covers_written E env t hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart, by simp, happ⟩
    · exact ⟨rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart, by simp, happ⟩
    · have hn : env "c" ≠ 0 := by simpa [CoverageReading.complex, nonzeroLead, c, v, z, evalWithPowers] using hc.2.2
      have hy := (happ.1 affineTest (by simp [affine])).2.2
      exact (hn (by simpa [affineTest, c, v, z, evalWithPowers] using hy)).elim

end QuadraticCoverage

/-- The two distinct-root charts and the repeated-root primitive cover the original source. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_01Rule024QuadraticPowerClosedForm rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads [rubi01_02_01_01Rule024QuadraticPowerClosedFormOnPrincipalRootChart, rubi01_02_01_01Rule024QuadraticPowerClosedFormOnOppositeRootChart, rubi01_02_01_01Rule024QuadraticPowerClosedFormAtRepeatedQuadraticRoot] .complex := by
  open QuadraticCoverage in
  refine ⟨by simp, ?_, ?_, fun E _ => cover E⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_01_01Rule024QuadraticPowerClosedForm.heads
      hypergeometric2F1_allHeadsHaveMeaning_complex
    refine ⟨E, sample, 0, hE, ?_, ?_⟩
    · have h3 := not_integer (n := 3) (by decide) (by decide)
      have h4 := not_integer (n := 4) (by decide) (by decide)
      norm_num at h3 h4
      norm_num [rubi01_02_01_01Rule024QuadraticPowerClosedForm, sample, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        intValue?_eq_some_iff, mul_div_assoc, h3, h4]
    · have hQ : ∀ᶠ x : ℂ in 𝓝 0, 2 + 3*x + x^2 ∈ Complex.slitPlane :=
        (show ContinuousAt (fun x : ℂ => 2 + 3*x + x^2) 0 by fun_prop).eventually_mem
          (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [hQ] with x hx
      simp [rubi01_02_01_01Rule024QuadraticPowerClosedForm, sample, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, FieldInterpretation.complex, Function.update,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        PrincipalDomain.complex, intValue?_eq_some_iff, hx,
        Complex.slitPlane_ne_zero hx]

end OSR.Rubi
