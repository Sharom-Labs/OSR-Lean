module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.VariantCoverage
import OSR.ComplexArctan
import OSR.Toolkit.ErrorIntegrals

import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Exponential inverse tangent rewrites at an isotropic affine intercept -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def isotropicInterceptHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.imaginaryUnit.sym, .point (fun xs => match xs with | [] => Complex.I | _ => 0) (fun xs => xs = []))] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def isotropicInterceptSample (d : ℂ) (s : String) : ℂ :=
  if s = "a" then Complex.I else if s = "c" then 0 else if s = "d" then d
  else if s = "b" ∨ s = "e" then 1 - Complex.I else 1

private def affineChart (x : ℂ) : ℂ := Complex.I + (1 - Complex.I) * x

private theorem affine_chart_at_one : affineChart 1 = 1 := by simp [affineChart]

private theorem positive_chart (f : ℂ → ℂ) (hc : Continuous f) (ht : f 1 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 (1 : ℂ), f x ∈ Complex.slitPlane :=
  hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ht)

private theorem half_i_not_integer (k : ℤ) : Complex.I * (1 / 2 : ℂ) ≠ ↑k := by
  intro h
  have h' := congrArg Complex.im h
  norm_num [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.normSq] at h'

local macro "iso_intercept" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, isotropicInterceptHeads, isotropicInterceptSample, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.args, Expr.closed, Function.update,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.I_sq,
    PrincipalDomain.complex, HeadInterpretation.ofList, lookupMeaning, assignmentWithIntegralValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- The printed tests allow `1+a²=0` on the integral-order alternative. -/
def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting with
    id := "integration.rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted"
    conditions := (rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.conditions.take 3)
    offCutComplex := [] }

def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads : List HeadSemantics := rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads

private theorem isotropicInterceptArctanAdmits :
    isotropicInterceptHeads.Admits HeadSemantics.complex rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads := by
  simp [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.heads, isotropicInterceptHeads, Heads.imaginaryUnit,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning]
  intro xs
  cases xs <;> rfl

private theorem isotropic_arctan_source :
    (CoverageReading.complex isotropicInterceptHeads).SourceAt rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted
      (isotropicInterceptSample (2 * Complex.I)) 1 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      iso_intercept [CoverageReading.complex, Heads.imaginaryUnit, half_i_not_integer, show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by norm_num⟩] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · have ha : Continuous affineChart := by unfold affineChart; fun_prop
    have hbase := positive_chart (fun x => (2 * Complex.I) * x + (1 - Complex.I) * x ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im])
    have harg := positive_chart (fun x => 1 + affineChart x ^ 2) (by fun_prop)
      (by simp [affine_chart_at_one, Complex.mem_slitPlane_iff])
    filter_upwards [hbase, harg] with x hx hz
    exact (by
      iso_intercept [CoverageReading.complex, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, affineChart, hx, hz]
      exact hz)

/-- The written scale is undefined although the moving affine argument is regular. -/
theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hE := isotropicInterceptArctanAdmits
  have hr := (h.2 isotropicInterceptHeads hE).2.2
  change rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted) rfl ?_ (isotropicInterceptSample (2 * Complex.I)) 1 isotropic_arctan_source.1 isotropic_arctan_source.2 ?_ hr
  · intro j hj
    simp only [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro Φ
    iso_intercept [CoverageReading.complex, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted, rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, Heads.imaginaryUnit]

/-- The printed tests allow `1+a²=0` on the integral-order alternative. -/
def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting with
    id := "integration.rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted"
    conditions := .nint (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))) ::
      .eq (.app2 .mul (.var "b") (.var "d"))
        (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "e")) ::
      (rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.conditions.drop 1 |>.take 2)
    offCutComplex := [] }

def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads : List HeadSemantics := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads

private theorem isotropicInterceptArccotAdmits :
    isotropicInterceptHeads.Admits HeadSemantics.complex rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads := by
  simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.heads, isotropicInterceptHeads, Heads.imaginaryUnit,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning]
  intro xs
  cases xs <;> rfl

private theorem isotropic_arccot_source :
    (CoverageReading.complex isotropicInterceptHeads).SourceAt rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted
      (isotropicInterceptSample (-2 * Complex.I)) 1 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      iso_intercept [CoverageReading.complex, Heads.imaginaryUnit, half_i_not_integer, show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by norm_num⟩] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · have ha : Continuous affineChart := by unfold affineChart; fun_prop
    have hbase := positive_chart (fun x => (-2 * Complex.I) * x + (1 - Complex.I) * x ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im])
    have haz := eventually_ne_nhds (show affineChart 1 ≠ 0 by simp [affine_chart_at_one])
    have harg : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + (affineChart x)⁻¹ ^ 2 ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun x => 1 + (affineChart x)⁻¹ ^ 2) 1 := by
        exact continuousAt_const.add ((ha.continuousAt.inv₀ (by simp [affine_chart_at_one])).pow 2)
      exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [affine_chart_at_one, Complex.mem_slitPlane_iff]))
    have hne : ∀ᶠ x in 𝓝 (1 : ℂ), affineChart x ≠ 0 := ha.continuousAt.eventually haz
    filter_upwards [hbase, hne, harg] with x hx h0 hz
    exact (by
      iso_intercept [CoverageReading.complex, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, affineChart, hx, h0, hz]
      exact ⟨Or.inl (by simpa only [neg_mul] using hx), Or.inl h0, by simpa only [affineChart, inv_pow] using hz⟩)

/-- The written scale is undefined although the moving affine argument is regular. -/
theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hE := isotropicInterceptArccotAdmits
  have hr := (h.2 isotropicInterceptHeads hE).2.2
  change rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted) rfl ?_ (isotropicInterceptSample (-2 * Complex.I)) 1 isotropic_arccot_source.1 isotropic_arccot_source.2 ?_ hr
  · intro j hj
    simp only [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro Φ
    iso_intercept [CoverageReading.complex, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted, rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting, Heads.imaginaryUnit]

abbrev inverseAngleAffine : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
abbrev inverseAngleArg (cot : Bool) : Expr :=
  if cot then .pow inverseAngleAffine (.int (-1)) else inverseAngleAffine
abbrev inverseAngleWeight : Expr :=
  .app2 .mul (.fn "u" (.args [.var "x"]))
    (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))
abbrev inverseAngleExp (z : Expr) : Expr := .app1 .exp (.app2 .mul (.var "n") (.app1 .arctan z))
abbrev inverseAngleI : Expr := .head ⟨"nums1", "i"⟩ (.args [])
abbrev inverseAngleOrder : Expr :=
  .app2 .div (.app2 .mul inverseAngleI (.var "n")) (.int 2)
abbrev inverseAnglePlus (z : Expr) : Expr := .app2 .add (.int 1) (.app2 .mul inverseAngleI z)
abbrev inverseAngleMinus (z : Expr) : Expr := .app2 .sub (.int 1) (.app2 .mul inverseAngleI z)
abbrev inverseAngleSplit (z : Expr) : Expr := .app2 .mul
  (.pow (inverseAngleMinus z) inverseAngleOrder)
  (.pow (inverseAnglePlus z) (.app1 .neg inverseAngleOrder))

/-- Split only the inverse-angle exponential, preserving both principal log
values. The quadratic power is not rescaled through a singular intercept. -/
def inverseAngleOnPrincipalFactors (r : CalculusRule) (cot : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "OnPrincipalFactors", shape := .antiderivRec, x := "x"
    conditions := [], offCutComplex := [], excluded := [], result := .var "I1"
    integrals := [("I1", .app2 .mul inverseAngleWeight (inverseAngleSplit (inverseAngleArg cot)))] }

local notation "D(" E ")" => HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
  (PowerExtension.complexWithHeads E) PrincipalDomain.complex ["x", "I1"]
local notation "V(" E ")" => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
  (PowerExtension.complexWithHeads E)

private theorem inverse_angle_split_value (z n : ℂ) (hm : 1 - Complex.I * z ≠ 0) (hp : 1 + Complex.I * z ≠ 0) :
    (1 - Complex.I * z) ^ (Complex.I * n / 2) * (1 + Complex.I * z) ^ (-(Complex.I * n / 2)) =
      Complex.exp (n * ComplexFunctions.arctan z) := by
  rw [Complex.cpow_def_of_ne_zero hm, Complex.cpow_def_of_ne_zero hp, ← Complex.exp_add]
  congr 1
  unfold ComplexFunctions.arctan ComplexFunctions.arctanh
  ring

private theorem inverse_angle_split_on_source {E : HeadInterpretation ℂ} {z : Expr} {ρ : String → ℂ}
    (hz : z.variesWith ["x", "I1"] = true) (hF : D(E) ρ (inverseAngleExp z))
    (hi : E.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : E.headDefined ⟨"nums1", "i"⟩ []) :
    D(E) ρ (inverseAngleSplit z) ∧ V(E) ρ (inverseAngleSplit z) = V(E) ρ (inverseAngleExp z) := by
  let w := V(E) ρ z
  have hF' : D(E) ρ z ∧ 1 + w ^ 2 ∈ Complex.slitPlane := by
    change True ∧ D(E) ρ z ∧ (match z.variesWith ["x", "I1"] with
      | true => 1 + w ^ 2 ∈ Complex.slitPlane | false => 1 + w ^ 2 ≠ 0) at hF
    simpa [hz] using hF
  obtain ⟨hp, hm⟩ := one_add_and_one_sub_mem_slitPlane (one_add_sq_mem_slitPlane_iff.1 hF'.2)
  have hp' : 1 + Complex.I * w ∈ Complex.slitPlane := hp
  have hm' : 1 - Complex.I * w ∈ Complex.slitPlane := hm
  have hvm : (inverseAngleMinus z).variesWith ["x", "I1"] = true := by
    simpa [Expr.variesWith, Expr.varList] using hz
  have hvp : (inverseAnglePlus z).variesWith ["x", "I1"] = true := hvm
  constructor
  · simp only [HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Int.cast_ofNat, Int.cast_one,
      true_and, hi, hi', hvm, hvp, inverseAngleOrder, inverseAngleI, inverseAngleMinus, inverseAnglePlus]
    exact ⟨⟨hF'.1, by norm_num, Or.inr (Or.inl hm')⟩, hF'.1, by norm_num, Or.inr (Or.inl hp')⟩
  · simpa only [inverseAngleSplit, inverseAngleMinus, inverseAnglePlus, inverseAngleOrder, inverseAngleI,
      inverseAngleExp, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Int.cast_ofNat, Int.cast_one, hi, w] using
      inverse_angle_split_value w (ρ "n") (Complex.slitPlane_ne_zero hm') (Complex.slitPlane_ne_zero hp')

private theorem inverse_angle_principal_factors (r : CalculusRule) (cot : Bool)
    (hb : r.body = .app2 .mul inverseAngleWeight (inverseAngleExp (inverseAngleArg cot))) :
    (inverseAngleOnPrincipalFactors r cot).HoldsForAllExponentsWithHeads [Heads.imaginaryUnit] .complex := by
  let s := inverseAngleOnPrincipalFactors r cot
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := [Heads.imaginaryUnit]) (by simp) hE
  refine ⟨by simp [inverseAngleOnPrincipalFactors], by simp [inverseAngleOnPrincipalFactors], ?_⟩

  change s.HoldsOnDomain _ _ (D(E)) (ConditionHoldsWithPrincipalValues _ _ .complex) s.body
  simp only [CalculusRule.HoldsOnDomain, s, inverseAngleOnPrincipalFactors, hb]
  intro env _ t hF
  let H := Expr.app2 .mul inverseAngleWeight (inverseAngleSplit (inverseAngleArg cot))
  have hv : ∀ᶠ v in 𝓝 t, D(E) (Function.update env "x" v) H ∧
      V(E) (Function.update env "x" v) H = V(E) (Function.update env "x" v) r.body := by
    filter_upwards [hF] with v hv
    have hz : (inverseAngleArg cot).variesWith ["x", "I1"] = true := by cases cot <;> decide
    obtain ⟨hd, he⟩ := inverse_angle_split_on_source hz hv.2 hi hi'
    refine ⟨⟨hv.1, hd⟩, ?_⟩
    rw [hb]
    change V(E) (Function.update env "x" v) inverseAngleWeight *
      V(E) (Function.update env "x" v) (inverseAngleSplit (inverseAngleArg cot)) =
      V(E) (Function.update env "x" v) inverseAngleWeight *
      V(E) (Function.update env "x" v) (inverseAngleExp (inverseAngleArg cot))
    rw [he]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hv.mono fun _ h => h.1
  · have h := hΦ ("I1", H) List.mem_cons_self
    rw [hv.self_of_nhds.2, hb] at h
    simpa [assignmentWithIntegralValues, Function.update, evalWithPowers] using h

def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors : CalculusRule :=
  inverseAngleOnPrincipalFactors rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting false

noncomputable def rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors_holds_complex :
    rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors.HoldsForAllExponentsWithHeads rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors.heads .complex :=
  inverse_angle_principal_factors _ false rfl

/-- The principal factors cover every written complex source point. -/
theorem rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted_covered_by_variants_complex :
    rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.CoveredByVariants rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingAsPrinted.heads
      [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors] .complex := by
  refine ⟨by simp, by decide, ⟨isotropicInterceptHeads, isotropicInterceptSample (2 * Complex.I), 1,
    isotropicInterceptArctanAdmits, isotropic_arctan_source⟩, ?_⟩
  intro E _ env t h
  exact ⟨rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors, List.mem_singleton_self _, by simp [rubi05_03_06Rule040FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingOnPrincipalFactors, inverseAngleOnPrincipalFactors], h.2⟩

def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors : CalculusRule :=
  inverseAngleOnPrincipalFactors rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting true

noncomputable def rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors_holds_complex :
    rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors.HoldsForAllExponentsWithHeads rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors.heads .complex :=
  inverse_angle_principal_factors _ true rfl

/-- The principal factors cover every written complex source point. -/
theorem rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted_covered_by_variants_complex :
    rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.CoveredByVariants rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingAsPrinted.heads
      [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors] .complex := by
  refine ⟨by simp, by decide, ⟨isotropicInterceptHeads, isotropicInterceptSample (-2 * Complex.I), 1,
    isotropicInterceptArccotAdmits, isotropic_arccot_source⟩, ?_⟩
  intro E _ env t h
  exact ⟨rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors, List.mem_singleton_self _, by simp [rubi05_03_06Rule076FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingOnPrincipalFactors, inverseAngleOnPrincipalFactors], h.2⟩

end OSR.Rubi
