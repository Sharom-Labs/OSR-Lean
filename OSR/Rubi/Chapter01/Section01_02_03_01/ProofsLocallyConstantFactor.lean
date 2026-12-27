module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.3.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.conditions rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.conditions F' rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.result rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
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
  have e0 : (4 * c) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (x) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (x) (n)))) (2 * p))⁻¹ * P.pow ((b + ((2 * c) * P.pow (x) (n))))
      (2 * p) = P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := ((2 * c) * (n * P.pow x (n + -1)))) u0 w0 e0
      (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.conditions rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.body rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.heads rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.heads]) rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting]))

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.conditions rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.conditions F' rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.result rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "mn" = mn, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d2 := a0.1
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d5 := a1.1
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) = P.pow x (((-1) * n)) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) := by
    try simp only [w1, w3, w4, w6, w7, w8]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n)))) (p)
      (P.pow (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (((-1) * n) * P.pow x (((-1) * n) + -1))) + (c * (n * P.pow x (n + -1))))) *
      (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))))⁻¹ = (((-1) * n)) * x⁻¹ +
      (((a * (n * P.pow x (n + -1))) + (c * ((2 * n) * P.pow x ((2 * n) + -1))))) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w1, w3, w4, w6, w7, w8]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) :=
      ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize ((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w1, w3, w4, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w3, w4, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.conditions rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.body rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-1) * (env "n")))
          (by grind)).zpow L (-2)).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := (env "n")) ((env "b")) (b := (env "a"))
        (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-1) * (env "n")))
          (by grind)).zpow L (-2)).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.heads rubi01_02_03_01Rule011PowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.heads]) rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting]))

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.heads rubi01_02_03_01Rule011PowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_off_all_cuts

theorem rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_01Rule008TrinomialPowerRewriting.conditions rubi01_02_03_01Rule008TrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.var "b")
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2))) (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))
        (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1))
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2)))) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule008TrinomialPowerRewriting.conditions F' rubi01_02_03_01Rule008TrinomialPowerRewriting.result rubi01_02_03_01Rule008TrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hc hF hz ⊢
  have qd := L.termIsDefined_of_defined hc.2.2.1
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at qd
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain rfl := q2
  have s2 := L.root_sq _ qd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  obtain ⟨hU, hV⟩ := hz
  have hT : P.powDefined (a + b * P.pow x n + c * P.pow x (2 * n)) p := by grind
  have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -s2
  have a0 : a ≠ 0 := by grind
  have h0 : c ≠ 0 := by grind
  have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
  have b1 := left_ne_zero_of_mul pn
  have b2 := right_ne_zero_of_mul pn
  have h1 := mul_inv_cancel₀ b1
  have h2 := mul_inv_cancel₀ b2
  have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
    linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
  have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
    linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a + b * P.pow x n + c * P.pow x (2 * n) = a * (1 + 2 * c * P.pow x n * (b + s)⁻¹) *
      (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) := by
    rw [hX]
    linear_combination -P.pow x n * p2 - c * P.pow x n ^ 2 * p1
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined a j (by grind)
  have ej : (a + b * P.pow x n + c * P.pow x (2 * n)) ^ j = a ^ j *
      (1 + 2 * c * P.pow x n * (b + s)⁻¹) ^ j * (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := logDeriv_of_eq_const_mul_product (u' := b * (n * P.pow x (n + -1)) + c *
      (2 * n * (P.pow x (n + -1) * P.pow x n))) (v' := 2 * c * (n * P.pow x (n + -1)) * (b + s)⁻¹)
      (w' := 2 * c * (n * P.pow x (n + -1)) * (b + -1 * s)⁻¹) t0 u0 v0 ev (by
        linear_combination -(n * P.pow x (n + -1)) * p2 - 2 * c * P.pow x n * (n * P.pow x (n + -1))
          * p1)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j a0
    rw [g1, g2, g3, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + 2 * c * P.pow x n * (b + s)⁻¹) p = y1 at *
    generalize P.pow (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) p = y2 at *
    generalize (1 + 2 * c * P.pow x n * (b + s)⁻¹) ^ j = y3 at *
    generalize (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) ^ j = y4 at *
    generalize a ^ j = y5 at *
    field_simp

theorem rubi01_02_03_01Rule008TrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_01Rule008TrinomialPowerRewriting.conditions rubi01_02_03_01Rule008TrinomialPowerRewriting.body rubi01_02_03_01Rule008TrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_01Rule008TrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.2.1
    slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hv ⊢
        grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := env "n") (by simp_all) (hF.mono fun v hv => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hv
        grind)).const_mul (c := 2 * env "c" * (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root
          (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹)
          (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting]
        ring⟩
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.2.1
    slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hv ⊢
        grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := env "n") (by simp_all) (hF.mono fun v hv => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hv
        grind)).const_mul (c := 2 * env "c" * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
          (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹)
          (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting]
        ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_01Rule008TrinomialPowerRewriting.heads rubi01_02_03_01Rule008TrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule008TrinomialPowerRewriting.heads]) rubi01_02_03_01Rule008TrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_01Rule008TrinomialPowerRewriting]))

open OSR.Calculus in
/-- `rubi01_02_03_01Rule008TrinomialPowerRewriting`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_01Rule008TrinomialPowerRewriting.withConstantsOffCut with id := "integration.rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_01Rule008TrinomialPowerRewriting.heads

theorem rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_01Rule008TrinomialPowerRewritingWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_01Rule008TrinomialPowerRewriting.heads]) rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
