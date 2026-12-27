module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.3.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Rule003CubicPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_01Rule003CubicPowerRewriting.conditions rubi01_03_01Rule003CubicPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "x"))), (.var "p")), ((.app2 .add (.app2 .mul (.int 3) (.var "a"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule003CubicPowerRewriting.conditions F' rubi01_03_01Rule003CubicPowerRewriting.result rubi01_03_01Rule003CubicPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_01Rule003CubicPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have dv00 : P.powDefined (((3 * a) + (((-1) * b) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have dv10 : P.powDefined (((3 * a) + ((2 * b) * x))) ((2 * p)) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    first | done | linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := logDeriv_of_two_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b ((2 * p)) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_03_01Rule003CubicPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_03_01Rule003CubicPowerRewriting.conditions rubi01_03_01Rule003CubicPowerRewriting.body rubi01_03_01Rule003CubicPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_03_01Rule003CubicPowerRewriting] at hc'
  simp only [rubi01_03_01Rule003CubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule003CubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rubi01_03_01Rule003CubicPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule003CubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rubi01_03_01Rule003CubicPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_03_01Rule003CubicPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule003CubicPowerRewriting.heads rubi01_03_01Rule003CubicPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule003CubicPowerRewriting.heads]) rubi01_03_01Rule003CubicPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_03_01Rule003CubicPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_03_01Rule003CubicPowerRewriting]))

theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.conditions rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "x"))), (.var "p")), ((.app2 .add (.app2 .mul (.int 3) (.var "a"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.conditions F' rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.result rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p at *
  obtain ⟨q1, q2⟩ := hc
  have dv00 : P.powDefined (((3 * a) + (((-1) * b) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have dv10 : P.powDefined (((3 * a) + ((2 * b) * x))) ((2 * p)) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    first | done | linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := logDeriv_of_two_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b ((2 * p)) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.conditions rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.body rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting] at hc'
  simp only [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.heads rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.heads]) rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting]))

theorem rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.conditions rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.body F'
      [((.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b"))
        (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a"))
        (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d")
        (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul
        (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))),
        (.var "p")), ((.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d")))
        (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))))
        (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.conditions F' rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.result rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨hW, hZ⟩ := hz
  obtain ⟨hE, hT⟩ := hF
  have t0 := L.pow.ne_zero _ _ hT
  have w0 := L.pow.ne_zero _ _ hW
  have z0 := L.pow.ne_zero _ _ hZ
  have k0 : 4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 q2)
  obtain ⟨κ, k1⟩ : ∃ κ, 4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 * κ = 1 := ⟨_, mul_inv_cancel₀ k0⟩
  have ev : a + b * x + c * x ^ 2 + d * x ^ 3 = κ *
      (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
      (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 := by
    refine mul_left_cancel₀ k0 ?_
    linear_combination (27 * a * d ^ 2 - c ^ 3 - 9 * d * (c ^ 2 - 3 * b * d) * x) * q1 -
      (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
        (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 * k1
  refine ⟨⟨⟨hE, hW⟩, hZ⟩, ⟨⟨t0, hT⟩, ⟨w0, hW⟩, z0, hZ⟩, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b + c * (2 * x ^ 1) + d * (3 * x ^ 2))
      (v' := d * (c ^ 2 + -1 * 3 * b * d))
      (w' := 2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
        (2 * (c ^ 2 + -1 * 3 * b * d))) t0 w0 (pow_ne_zero 2 z0) ev (by
        refine mul_left_cancel₀ k0 ?_
        linear_combination (-9 * d * (c ^ 2 - 3 * b * d)) * q1 -
          (d * (c ^ 2 + -1 * 3 * b * d) * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) *
            x) ^ 2 +
            (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
              (2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
              (2 * (c ^ 2 + -1 * 3 * b * d)))) * k1)
    have s2 : 2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
        (2 * (c ^ 2 + -1 * 3 * b * d)) * ((b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) *
          x) ^ 2)⁻¹ =
        2 * (2 * (c ^ 2 + -1 * 3 * b * d) *
          (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x)⁻¹) := by
      generalize b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x = y at *
      field_simp
    linear_combination p * s + p * s2
  · have n1 := L.pow_ne hW
    have n2 := L.pow_ne hZ
    generalize P.pow (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x)
      p = y1 at *
    generalize P.pow (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) (2 * p) = y2 at *
    field_simp

theorem rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.conditions rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.body rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting] at hc'
  simp only [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "d") * (((env "c")) ^ 2 +
        ((((-1) * 3) * (env "b")) * (env "d"))))) (by grind)).const_add
        (((((env "c")) ^ 3 + (((((-1) * 4) * (env "b")) * (env "c")) * (env "d"))) +
        ((9 * (env "a")) * ((env "d")) ^ 2)))).congr fun v => by
      slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (2 * (((env "c")) ^ 2 +
        ((((-1) * 3) * (env "b")) * (env "d"))))) (by grind)).const_add
        ((((env "b") * (env "c")) + ((((-1) * 9) * (env "a")) * (env "d"))))).congr fun v => by
      slope_values [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.heads rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.heads]) rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting]))

end OSR.Rubi
