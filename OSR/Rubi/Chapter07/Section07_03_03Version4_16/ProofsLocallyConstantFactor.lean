module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 7.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "d") (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions F' rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p)
      (P.pow ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + ((c * (x) ^ 2) * (d)⁻¹))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + (((c * (2 * x ^ 1 * 1)) * (d)⁻¹)) * ((1 + ((c * (x) ^ 2) * (d)⁻¹)))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + ((c * (x) ^ 2) * (d)⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc'
  simp only [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads]) rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]))

theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

theorem rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))), (.var "p")),
        ((.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions F' rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (((-1) * a) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + (((-1) * a) * x))) (p) (P.pow ((1 + (((-1) * a) * x))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have dv10 : P.powDefined ((1 + (a * x))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P ((1 + (a * x))) (p) (P.pow ((1 + (a * x))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d3 := v10.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + (((-1) * a) * x))) * ((1 + (a * x)))
      := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + ((((-1) * a) * 1)) * ((1 + (((-1) * a) * x)))⁻¹ + ((a * 1)) * ((1 + (a * x)))⁻¹
      := logDeriv_of_monomial_mul_two_factors u0n v00n v10n x0 (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (((-1) * a) * x)) = v0b at *
    generalize (1 + (a * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b (p) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc'
  simp only [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "a"))) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "a")) (by grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads]) rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting]))

theorem rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

theorem rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.conditions rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.body F'
      [((.var "x"), (.var "p")), ((.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.conditions F' rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.result rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have a0 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (c * ((d * x))⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + (c * ((d * x))⁻¹))) (p) (P.pow ((1 + (c * ((d * x))⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * x)) = (d) * x * ((1 + (c * ((d * x))⁻¹))) := by
    all_goals try generalize P.pow x (p) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * x))) (p) (P.pow ((c + (d * x))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (1) * x⁻¹ + ((c *
      ((-1) * ((d * x)) ^ (-2 : ℤ) * (d * 1)))) * ((1 + (c * ((d * x))⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n
      v00n x0 (by
    try generalize P.pow x (p) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (c * ((d * x))⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (p) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.conditions rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.body rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hc'
  simp only [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting]
      try ring⟩
  · exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hv ⊢
      grind,
      (((((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d")) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := (env "c")) (by grind)).const_add (1)).congr fun v => by
      slope_values [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads]) rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting]))

theorem rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_off_all_cuts

end OSR.Rubi
