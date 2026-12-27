module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_03Rule021PowerOfXPowerSumRewriting.conditions rubi01_03_03Rule021PowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "r")), ((.var "x"), (.var "s")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "r"))),
        ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x")
        (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule021PowerOfXPowerSumRewriting.conditions F' rubi01_03_03Rule021PowerOfXPowerSumRewriting.result rubi01_03_03Rule021PowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "Fx" = Fx, env "a" = a, env "b" = b, env "p" = p, env "r" = r, env "s" = s at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerEquals P x (r) (P.pow x (r)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (s) (P.pow x (s)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((p * r)) (P.pow x ((p * r))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (s + ((-1) * r))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (r + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (s + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((s + ((-1) * r)) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)
      (P.pow ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d8 := v00.1
  have e0 : ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) = P.pow x (r) *
      ((a + (b * P.pow (x) ((s + ((-1) * r)))))) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (r) = y0 at *
    all_goals try generalize P.pow x (s) = y1 at *
    all_goals try generalize P.pow x ((p * r)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)
      (P.pow (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  have l0 : (((a * (r * P.pow x (r + -1))) + (b * (s * P.pow x (s + -1))))) *
      (((a * P.pow (x) (r)) + (b * P.pow (x) (s))))⁻¹ = (r) * x⁻¹ +
      ((b * ((s + ((-1) * r)) * P.pow x ((s + ((-1) * r)) + -1)))) *
      ((a + (b * P.pow (x) ((s + ((-1) * r))))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w4, w5, w6, w7]
    try generalize P.pow x (r) = y0 at *
    try generalize P.pow x (s) = y1 at *
    try generalize P.pow x ((p * r)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (a + (b * P.pow (x) ((s + ((-1) * r))))) = v0b at *
    try simp only [w4, w5, w6, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (r) = y0 at *
    try generalize P.pow x (s) = y1 at *
    try generalize P.pow x ((p * r)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_03_03Rule021PowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_03_03Rule021PowerOfXPowerSumRewriting.conditions rubi01_03_03Rule021PowerOfXPowerSumRewriting.body rubi01_03_03Rule021PowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_03_03Rule021PowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "s") + ((-1) * (env "r")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "r")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "s"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := ((env "s") + ((-1) * (env "r")))) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "s") + ((-1) * (env "r")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "r")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "s"))
          (by grind))).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads rubi01_03_03Rule021PowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads]) rubi01_03_03Rule021PowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_03_03Rule021PowerOfXPowerSumRewriting]))

theorem rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads rubi01_03_03Rule021PowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
