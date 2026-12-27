module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Expanding the hyperbolic cosine without differentiating its argument -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the original weight and replace `cosh U` by the two exponentials.
Neither new integrand requires taking a power of the logarithm's argument. -/
def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion : CalculusRule :=
  let W := Expr.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))
    (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f")
      (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))
  let U := Expr.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))
  { rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion with
    id := "integration.rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion"
    conditions := []
    offCutComplex := []
    result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "I1") (.var "I2"))
    integrals := [("I1", .app2 .mul W (.app1 .exp (.app1 .neg U))),
      ("I2", .app2 .mul W (.app1 .exp U))] }

noncomputable def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion.heads : List HeadSemantics := []

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion.heads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  have C := TrigAndExpLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Function.update, C.cosh_exp] at hF ⊢
  obtain ⟨hW, hU⟩ := hF
  refine ⟨⟨hW, hU.1⟩, ?_⟩
  rw [← C.exp_neg]; ring

/-- At `x=1`, `c=-1`, `f=0` and the other parameters `1`, the argument of the old cut is `-1`. -/
def coshLogCutSample (s : String) : ℂ := if s = "c" then -1 else if s = "f" then 0 else 1

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion_instance :
    IntegralCutPointInstance rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.offCutComplex[0]! coshLogCutSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion]
  · have hn : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < (1 : ℂ).re))
    filter_upwards [hn] with x hx
    have hx0 := Complex.slitPlane_ne_zero (Or.inl hx : x ∈ Complex.slitPlane)
    integral_cut_point_values [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion]
    norm_num [coshLogCutSample]
    tauto
  · integral_cut_point_values [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionExponentialExpansion, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion]
    norm_num [coshLogCutSample]

end OSR.Rubi
