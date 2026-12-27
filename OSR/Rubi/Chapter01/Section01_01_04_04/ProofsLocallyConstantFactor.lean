module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.1.4.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "j")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d4 := a2.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w3]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    try simp only [w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "j")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  have e0 : (c * x) = (c) * x := by
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "j")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d4 := a2.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w3]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    try simp only [w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "j")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  have e0 : (c * x) = (c) * x := by
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]))

end OSR.Rubi
