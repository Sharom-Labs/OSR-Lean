module

public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedRules001To032
public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.AffineQuadraticResonance
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.PolynomialQuadraticOrderSplitting
import OSR.Toolkit.UndefinedWrittenResult
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Refutations

@[expose] public section
noncomputable section

/-! # Common-root factorizations without division by the affine intercept -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample


namespace WrittenWeightedCofactors
abbrev v := Expr.var

abbrev z := Expr.int

abbrev mul := Expr.app2 .mul

abbrev add := Expr.app2 .add

abbrev pw := Expr.pow

abbrev x := v "x"

abbrev L := add (v "d") (mul (v "e") x)

abbrev W := Expr.fn "Pq" (.args [x])

abbrev C := mul (AffineQuadraticResonance.secondFactor) (pw (pw (v "e") (z 2)) (z (-1)))

end WrittenWeightedCofactors

open WrittenWeightedCofactors

/-- Factor the integral power through the cofactor expressed using only the matched slope. -/
def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor : CalculusRule :=
  { rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting with
    id := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.id ++ "BySlopeCofactor",
    integrals := [("I1", mul (mul (pw L (add (v "m") (v "p"))) (pw C (v "p"))) W)] }

noncomputable def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor.heads : List HeadSemantics := [Heads.isPolynomial]

private theorem cofactor_power {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (law : InterpretationLaws I P)
    {a b c d e m p t : K} (he : e ≠ 0) (hr : c*d^2 - b*d*e + a*e^2 = 0)
    (k : ℤ) (hk : p = k)
    (hL : P.powDefined (d+e*t) m) (hQ : P.powDefined (a+b*t+c*t^2) p) :
    let C := (b*e + -(c*d) + c*e*t) * (e^2)⁻¹
    P.powDefined (d+e*t) (m+p) ∧ P.powDefined C p ∧
      P.pow (d+e*t) (m+p) * P.pow C p = P.pow (d+e*t) m * P.pow (a+b*t+c*t^2) p := by
  dsimp
  let C := (b*e + -(c*d) + c*e*t) * (e^2)⁻¹
  change P.powDefined (d+e*t) (m+p) ∧ P.powDefined C p ∧ _
  have hF : a+b*t+c*t^2 = (d+e*t)*C := by
    dsimp [C]
    field_simp
    linear_combination AffineQuadraticResonance.common_root_factor hr t
  have hC : C ≠ 0 := by
    intro hz
    exact law.pow.ne_zero _ _ hQ (by rw [hF, hz, mul_zero])
  obtain ⟨hm, hv⟩ := law.pow_shift_int (q := m+p) hL k (by rw [hk])
  have hc := law.pow_eq_of_zpow_eq (v := C) (e := p) (r := C^k) k hC hk rfl
  refine ⟨hm, hc.1, ?_⟩
  rw [hv, hc.2, hk, law.pow.pow_int, hF, mul_zpow (d+e*t) C, mul_assoc]

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (law : InterpretationLaws I P) :
    let r := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  refine law.reductionHolds_of_linear_combination (by decide) fun env hc t h => ?_
  simp [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, Function.update] at hc h ⊢
  obtain ⟨_, _, hr, ⟨k, hk⟩, he, _⟩ := hc
  have hr' : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hr
  obtain ⟨hm, hp, hv⟩ := cofactor_power law he hr' k hk h.1.1 h.2
  refine ⟨⟨⟨hm, ?_, hp⟩, h.1.2⟩, ?_⟩
  · exact he
  · linear_combination (I.ext.fn "Pq" [t]) * hv

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor.heads, Heads.isPolynomial],
    fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor .complex := .of_off_all_cuts rfl <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor.heads, Heads.isPolynomial],
    fun E _ => rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

private def sample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "d" ∨ s = "a" then 0 else 1

private theorem real_sample_bases : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < t+t^2 := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact ⟨ht, add_pos_of_pos_of_nonneg ht (sq_nonneg _)⟩

private theorem complex_sample_bases : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧ t+t^2 ∈ Complex.slitPlane :=
  (show ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane from
    Complex.isOpen_slitPlane.mem_nhds (by simp)).and
    ((show ContinuousAt (fun t : ℂ => t+t^2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

local macro "read_cofactor_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting,
    CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    sample, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne,
    Heads.IsPolynomialFunction, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    Expr.args, List.head!, $ts,*])

/-- A regular positive source at `1` does not make the displayed `0/0` in the residual defined. -/
theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .real := by
  intro h
  have h' := h.2 (polynomialWeightOne ℝ) polynomialWeightOne_admits_real
  apply not_holdsOnDomain_of_reduction_residual_undefined
    (r := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting) rfl sample 1 ?_ ?_ _ (List.mem_cons_self ..) ?_ h'
  · read_cofactor_real []
    exact ⟨1, fun t => by simp⟩
  · filter_upwards [real_sample_bases] with t ⟨ht, hq⟩
    read_cofactor_real [ht, hq, ht.ne', hq.ne']
  · read_cofactor_real []
    norm_num [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, Function.update, sample]

local macro "read_cofactor_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| complex_defined [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting,
    CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    sample, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne,
    Heads.IsPolynomialFunction, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts,
    HaveValuesSomewhereOffCuts, Expr.args, $ts,*])

/-- The same undefined constant divisor refutes the principal complex rule. -/
theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting .complex := by
  intro h
  have h' := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ polynomialWeightOne_admits_complex
  apply not_holdsOnDomain_of_reduction_residual_undefined
    (r := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting) rfl sample 1 ?_ ?_ _ (List.mem_cons_self ..) ?_ h'
  · read_cofactor_complex []
    exact ⟨1, fun t => by read_cofactor_complex []⟩
  · filter_upwards [complex_sample_bases] with t ⟨ht, hq⟩
    read_cofactor_complex [ht, hq, Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq]
  · read_cofactor_complex []

/-- The two rules have identical source selectors and the same local source domain. -/
theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor] .real := by
  refine ⟨by simp, ?_, ⟨_, sample, 1, polynomialWeightOne_admits_real, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_cofactor_real []
    exact ⟨1, fun t => by read_cofactor_complex []⟩
  · filter_upwards [real_sample_bases] with t ⟨ht, hq⟩
    read_cofactor_real [ht, hq, ht.ne', hq.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor, by simp, h.1, h.2⟩

/-- The two rules have identical source selectors and the same local source domain. -/
theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.heads [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor] .complex := by
  refine ⟨by simp, ?_, ⟨_, sample, 1, polynomialWeightOne_admits_complex, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_cofactor_complex []
    exact ⟨1, fun t => by read_cofactor_complex []⟩
  · filter_upwards [complex_sample_bases] with t ⟨ht, hq⟩
    read_cofactor_complex [ht, hq, Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq]
  · intro E _ env t h
    exact ⟨rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingBySlopeCofactor, by simp, h.1, h.2⟩

end OSR.Rubi
