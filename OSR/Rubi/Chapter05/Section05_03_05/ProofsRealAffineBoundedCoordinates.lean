module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules013To016
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealInverseAngleLogParts
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Real bounded coordinates for affine inverse angles over binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealAffineBoundedCoordinates

def arg (cot : Bool) : Expr :=
  let u := Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))
  if cot then .pow u (.int (-1)) else u

def body (v : Expr) : Expr :=
  .app2 .mul v (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))

def bounded (v : Expr) : Expr :=
  .app1 .arcsin (.app2 .div v (.app2 .root (.app2 .add (.int 1) (.pow v (.int 2))) (.int 2)))

def chart (r : CalculusRule) (cot : Bool) : CalculusRule :=
  { r with
    body := body (.app1 .arctan (arg cot))
    result := .var "I1"
    integrals := [("I1", body (bounded (arg cot)))]
    offCutComplex := []
    description := "Replace the complex logarithms with a bounded real arcsine coordinate"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem domain (v : ℝ) :
    0 ≤ 1 + v^2 ∧ √(1 + v^2) ≠ 0 ∧ -1 ≤ v / √(1 + v^2) ∧ v / √(1 + v^2) ≤ 1 := by
  have hp : 0 < 1 + v^2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have h := Real.sq_sqrt hp.le
  refine ⟨hp.le, hs.ne', (le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩
  · by_contra! H; nlinarith
  · by_contra! H; nlinarith

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cot <;> intro env _ t hF
  all_goals
    simp [arg, body, bounded, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two, FieldInterpretation.real,
      pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
      intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -inv_pow] at hF ⊢
    simp only [← Real.arctan_eq_arcsin]
    refine ⟨?_, fun _ hI => hI⟩
  case false =>
    have h := Filter.Eventually.of_forall (fun v : ℝ => domain (env "a"+env "b"*v)) (f := 𝓝 t)
    refine ⟨⟨⟨h.mono (fun _ hv => hv.1), h.mono (fun _ hv => hv.2.1)⟩,
      h.mono (fun _ hv => hv.2.2.1), h.mono (fun _ hv => hv.2.2.2)⟩, hF⟩
  case true =>
    have h := Filter.Eventually.of_forall (fun v : ℝ => domain (env "a"+env "b"*v)⁻¹) (f := 𝓝 t)
    refine ⟨⟨⟨hF.1, ⟨hF.1, h.mono (fun _ hv => hv.1)⟩, h.mono (fun _ hv => hv.2.1)⟩,
      h.mono (fun _ hv => hv.2.2.1), h.mono (fun _ hv => hv.2.2.2)⟩, hF.2⟩

end RealAffineBoundedCoordinates

/-- Use a bounded real inverse-angle coordinate and retain the whole binomial denominator. -/
def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealAffineBoundedCoordinates.chart rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion false with id := "integration.rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineBoundedCoordinates.holds E rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion false rfl rfl⟩

/-- Use a bounded real inverse-angle coordinate and retain the whole binomial denominator. -/
def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate : CalculusRule :=
  { RealAffineBoundedCoordinates.chart rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion true with id := "integration.rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate" }

def rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate_holds_real :
    rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate.HoldsForAllExponentsWithHeads rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate.heads .real :=
  ⟨by simp [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansionRealArcsineCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineBoundedCoordinates.holds E rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion true rfl rfl⟩

/-- With a=0 and b=c=d=n=1, the weighted angle has nonzero derivative at x=1. -/
private theorem affine_angle_example (cot : Bool) :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt
      (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t) * (1+t)⁻¹) v 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hU : HasDerivAt (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := hasDerivAt_scaled_arctan 1 1
      norm_num [s] at h ⊢
      exact h
    · have h := hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)
      norm_num [s] at h ⊢
      exact h
  have h := hU.fun_mul ((d.const_add 1).inv (by norm_num))
  refine ⟨s/4 - Real.pi/16, ?_, ?_⟩
  · cases cot <;> simp [s] <;> linarith [Real.pi_lt_four, Real.pi_pos]
  · exact h.congr_deriv (by cases cot <;> norm_num [s, Real.arctan_one] <;> ring)

end OSR.Rubi
