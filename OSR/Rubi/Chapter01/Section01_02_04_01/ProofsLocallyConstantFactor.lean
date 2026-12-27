module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.2.4.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.conditions rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.body F'
      [((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), ((.var "x"), (.var "n")),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.conditions F' rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.result rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "q" = q, env "r" = r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerEquals P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a0.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-4)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-4))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹)
      (I.root (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) 2) := ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2 := by grind
  have u0n : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) ((2)⁻¹)
      (I.root ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2) := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.conditions rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.body rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.heads rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting.heads]) rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting]))

theorem rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.conditions rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.body F'
      [((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), ((.var "x"), (.var "n")),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.conditions F' rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.result rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "q" = q, env "r" = r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerEquals P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a0.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-4)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-4))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹)
      (I.root (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) 2) := ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2 := by grind
  have u0n : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) ((2)⁻¹)
      (I.root ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2) := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.conditions rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.body rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.heads rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting.heads]) rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting]))

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.conditions rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "q")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "q"))),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.conditions F' rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.result rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "r" =
      r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerEquals P x (q) (P.pow x (q)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((p * q)) (P.pow x ((p * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-1)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a2.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) (P.pow
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p))
      := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d12 := v00.1
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x (q) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((p * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) (p) (P.pow
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))
      (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d13 := u00.1
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.conditions rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.body rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExtension.complexWithHeads E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.heads rubi01_02_04_01Rule008PowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.heads]) rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting]))

end OSR.Rubi
