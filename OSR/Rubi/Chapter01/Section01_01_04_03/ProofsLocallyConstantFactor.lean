module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.1.4.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr} {cs : List Condition}
    (hc0 : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "j")), ((.var "x"), (.var "n")), ((.var "x"), (.var "m")),
        ((.var "x"), (.app2 .mul (.var "j") (.var "p"))),
        ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))), (.var "p"))])
        :
    ReductionHoldsForAllExponents I P "x" cs F' rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.result rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hc := hc0 env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "j" = j, env "jn"
      = jn, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [m] = K1 at *
  generalize I.ext.fn "k1" [p] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩, q1, q2, q3⟩ := hc
  subst hj1
  subst hj2
  obtain rfl : (j + n) = jn := q1.symm
  have a0 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a3 : PowerEquals P x ((j * p)) (P.pow x ((j * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.add L a1).congr (b := (j + n)) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := (((a2.add L ((PowerEquals.int L x0 j1).zpow L (-1))).add L a3).add L
      ((a0.zpow L j2).zpow L (-1))).congr (b := ((m + ((-1) * ((j1 : ℤ) : 𝕜))) +
      (j * (p + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a2.add L a3).congr (b := (m + (j * p))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (((PowerEquals.int L x0 (-1)).add L a0).add L a1).congr (b := ((j + n) + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((a + (b * P.pow (x) (n)))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((a + (b * P.pow (x) (n)))) (p) (P.pow ((a + (b * P.pow (x) (n)))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (e * x) = (e) * x := by
    try simp only [w2, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (j) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals try generalize P.pow x ((j * p)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))) = P.pow x (j) *
      ((a + (b * P.pow (x) (n)))) := by
    try simp only [w2, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (j) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals try generalize P.pow x ((j * p)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n))))) (p)
      (P.pow (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n))))) (p)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d13 := u10.1
  obtain ⟨d14, w14⟩ := (u10.add L ((PowerEquals.int L u1n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l1 : (((a * (j * P.pow x (j + -1))) + (b * ((j + n) * P.pow x ((j + n) + -1))))) *
      (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))))⁻¹ = (j) * x⁻¹ +
      ((b * (n * P.pow x (n + -1)))) * ((a + (b * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0
      (by
    try simp only [w2, w4, w5, w6, w7, w8]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow x ((j * p)) = y3 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c141 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j2 : ℤ) : 𝕜)) + p)) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w14 ⊢
    generalize (a + (b * P.pow (x) (n))) = v0b at *
    try simp only [w2, w4, w5, w6, w7, w8, w9, w12, w14, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w2, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow x ((j * p)) = y3 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (m) = yv1 at *
    try generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.conditions rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.body rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads]) rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => h) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]))

end OSR.Rubi
