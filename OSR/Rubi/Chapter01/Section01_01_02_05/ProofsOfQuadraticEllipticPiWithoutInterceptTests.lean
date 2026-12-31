module

public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules017To019
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # The written elliptic chart and a rationalized numerator

The numerator quadratic is positive on the written real source. Rationalizing
its square root reduces to two integrals with all the radicals in the denominator,
without normalizing by the other two intercepts.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace QuadraticEllipticWithoutInterceptTests

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev inv (u : Expr) := u.pow (.int (-1))
abbrev root (u : Expr) := Expr.app2 .root u (.int 2)
abbrev xSquared := (v "x").pow (.int 2)
abbrev quadratic (a b : String) := add (v a) (mul (v b) xSquared)
abbrev selector : Condition := .gt (mul (v "d") (inv (v "c"))) (.int 0)
abbrev residualExpr := inv (mul (mul (quadratic "a" "b") (root (quadratic "c" "d"))) (root (quadratic "e" "f")))

def sample (e : ℝ) (k : String) : ℝ := if k = "e" then e else if k = "f" then 2 else 1

theorem sample_source : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1+x^2 ∧ 0 < -1+2*x^2 :=
  ((show ContinuousAt (fun x : ℝ => -1+2*x^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))).mono
    fun x hx => ⟨by positivity, hx⟩

end QuadraticEllipticWithoutInterceptTests

open QuadraticEllipticWithoutInterceptTests

/-- Only the written positive slope ratio is required on the source. -/
def rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted : CalculusRule :=
  { rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.id ++ "AsPrinted"
    offCutComplex := []
    conditions := [selector] }

noncomputable def rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted.heads : List HeadSemantics := [Heads.ellipticPi]

/-- At `e=-1,f=2` with the other coefficients one and `x=1`, the source
radicands are `2` and `1`, but the displayed result takes `√(-1/2)`. -/
theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted.heads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted) rfl (sample (-1)) 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, selector, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [sample_source] with x hx
    have he : 1 ≤ 2*x^2 := by linarith [hx.2]

    real_defined [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, sample, Function.update, hx.1, he, hx.2, hx.1.ne',
      (Real.sqrt_pos.2 hx.2).ne', FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · real_defined [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, sample, Function.update, Real.sqrt_one,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- Multiply numerator and denominator by the numerator radical and distribute
its square. The written positive ratio already guarantees that this root is nonzero. -/
def rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator : CalculusRule :=
  { rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted with
    id := rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm.id ++ "ByRationalizingNumerator"
    shape := .antiderivRec
    result := add (mul (v "c") (v "I1")) (mul (v "d") (v "I2"))
    integrals := [("I1", residualExpr), ("I2", mul xSquared residualExpr)] }

def rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator.heads rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, selector, residualExpr, quadratic, xSquared, v] at hc ht ⊢
  read_rule at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ht ⊢
  obtain ⟨⟨-, hnonneg⟩, hE, hD⟩ := ht
  have hC : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (c+d*t^2) 2 :=
    (real_rootDefined_iff _).2 hnonneg
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have c0 : c ≠ 0 := hc.1
  have hScale : c + d*t^2 = c * (1 + (d*c⁻¹)*t^2) := by field_simp
  have hpos : 0 < 1 + (d*c⁻¹)*t^2 := by have hp : 0 < d * c⁻¹ := hc.2; positivity
  have cp : 0 < c := lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hScale ▸ hnonneg) hpos) c0.symm
  have cval : 0 < c + d*t^2 := by rw [hScale]; positivity
  have rr := (Real.sqrt_pos.2 cval).ne'
  refine ⟨fun _ => 0, fun _ => c, fun _ => d, 0, fun _ _ _ => by simp,
    hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · exact ⟨⟨hC, hE⟩, by rw [mul_right_comm]; exact mul_ne_zero hD (by simpa only [rv] using rr)⟩
  · exact ⟨⟨hC, hE⟩, by rw [mul_right_comm]; exact mul_ne_zero hD (by simpa only [rv] using rr)⟩
  · simp only [rv, zero_add]
    have he0 : √(e + f*t^2) ≠ 0 := by exact right_ne_zero_of_mul (by simpa only [rv] using hD)
    have ha0 := left_ne_zero_of_mul hD
    field_simp [rr, he0, ha0]
    rw [mul_comm (t^2) d, mul_comm (t^2) f]
    have hz := Real.sq_sqrt cval.le
    generalize c + d*t^2 = C at hz rr ⊢
    field_simp
    exact hz.symm

/-- The rationalized reduction covers the whole source without inspecting the elliptic arguments. -/
theorem rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted.heads [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormByRationalizingNumerator] .real := by
  have hm : AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted.heads := by
    simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted.heads, Heads.ellipticPi]
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hm
  refine ⟨by simp, ?_, ⟨E, sample (-1), 1, hE, ?_, ?_⟩, ?_⟩
  · intro r h
    obtain rfl := List.mem_singleton.1 h
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, selector, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · simp only [CoverageReading.real]
    filter_upwards [sample_source] with x hx
    have he : 1 ≤ 2*x^2 := by linarith [hx.2]
    real_defined [rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedFormAsPrinted, rubi01_01_02_05Rule019ThreeQuadraticBinomialPowersClosedForm, sample, Function.update, hx.1, he, hx.2, hx.1.ne',
      (Real.sqrt_pos.2 hx.2).ne', FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
