module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.3.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := ((2 * c) * (n * P.pow x (n + -1)))) u0 w0 e0
      (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * (I.ext.fn "Pq" [x]) * h5

theorem rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl := q1
  obtain ⟨k, hk⟩ := q2
  have hd : P.powDefined (d * x) m := by grind
  have y0 := L.pow.ne_zero _ _ hd
  have d0 := left_ne_zero_of_mul y0
  have x0 := right_ne_zero_of_mul y0
  have rx := L.root_of_half _ _ 1 hz (by norm_num)
  have ry := L.root_of_half _ _ k hd (by push_cast; linear_combination hk)
  obtain ⟨m1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (k + -1) m hz hz (by push_cast; linear_combination hk)
  have hy := L.root_pow _ 2⁻¹ ry y0
  obtain ⟨-, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (k + -1) m hy hy (by push_cast; linear_combination hk)
  have em : m + -1 * 2⁻¹ = ((k + -1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination hk
  have e3 : P.pow d (m + -1 * 2⁻¹) = d ^ (k + -1) := by
    rw [em, L.pow.pow_int]
  have m3 : P.powDefined d (m + -1 * 2⁻¹) := em ▸ L.pow.int_defined _ _ d0
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  rw [e1, e2, e3]
  simp only [zpow_zero, zpow_one, mul_one, mul_zpow, L.pow_half _ x0, L.pow_half _ y0]
  have r0 := L.root_ne_zero rx x0
  field_simp

theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hx ⊢
  have x0 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q3
    slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k, hk⟩ := q2
  have hd : (PowerExtension.realWithHeads E).powDefined (d * x) m := by grind
  have ry := (InterpretationLaws.realWithHeads E).root_of_half _ _ k hd (by
    push_cast; linear_combination hk)
  have y0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  exact powDefined_of_mul_of_int_or_pos_real ((InterpretationLaws.realWithHeads E).root_pow _ 2⁻¹ ry y0) (.inr x0) rfl

theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl := q1
  obtain ⟨k, hk⟩ := q2
  have hd : P.powDefined (d * x) m := by grind
  have y0 := L.pow.ne_zero _ _ hd
  have d0 := left_ne_zero_of_mul y0
  have x0 := right_ne_zero_of_mul y0
  have rx := L.root_of_half _ _ 1 hz (by norm_num)
  have ry := L.root_of_half _ _ (k + 1) hd (by push_cast; linear_combination hk)
  obtain ⟨m1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k m hz hz (by push_cast; linear_combination hk)
  have hy := L.root_pow _ 2⁻¹ ry y0
  obtain ⟨-, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 k m hy hy (by push_cast; linear_combination hk)
  have em : m + 1 * 2⁻¹ = ((k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination hk
  have e3 : P.pow d (m + 1 * 2⁻¹) = d ^ (k + 1) := by
    rw [em, L.pow.pow_int]
  have m3 : P.powDefined d (m + 1 * 2⁻¹) := em ▸ L.pow.int_defined _ _ d0
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  rw [e1, e2, e3]
  have r0 := L.root_ne_zero rx x0
  have r1 := L.root_ne_zero ry y0
  have s0 := L.root_sq _ rx
  have s1 := L.root_sq _ ry
  simp only [zpow_zero, zpow_one, mul_one, mul_zpow, L.pow_half _ x0, L.pow_half _ y0,
    zpow_add₀ d0]
  field_simp
  rw [s0, s1]

theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc hx ⊢
  have x0 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q3
    slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k, hk⟩ := q2
  have hd : (PowerExtension.realWithHeads E).powDefined (d * x) m := by grind
  have ry := (InterpretationLaws.realWithHeads E).root_of_half _ _ (k + 1) hd (by
    push_cast; linear_combination hk)
  have y0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  exact powDefined_of_mul_of_int_or_pos_real ((InterpretationLaws.realWithHeads E).root_pow _ 2⁻¹ ry y0) (.inr x0) rfl

theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting]))

end OSR.Rubi
