module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.3.8: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions F' rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.result rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.body rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads]) rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]))

theorem rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions F' rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.result rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.body rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting]))

theorem rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions F' rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.result rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.body rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads]) rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]))

theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2"))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.conditions F' rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.result rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "c" = c, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hU : P.powDefined (a1' + b1' * P.pow x n) p := by grind
  have hW : P.powDefined (a2' + b2' * P.pow x n) p := by grind
  have hV : P.powDefined (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p := hz
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a1' * a2' + b1' * b2' * P.pow x (2 * n) = 1 * (a1' + b1' * P.pow x n) *
      (a2' + b2' * P.pow x n) := by
    rw [hX]
    linear_combination -P.pow x n * q2
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  have ej : (a1' * a2' + b1' * b2' * P.pow x (2 * n)) ^ j = (a1' + b1' * P.pow x n) ^ j *
      (a2' + b2' * P.pow x n) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := logDeriv_of_eq_const_mul_product (u' := b1' * b2' * (2 * n * (P.pow x (n + -1) * P.pow x n)))
      (v' := b1' * (n * P.pow x (n + -1))) (w' := b2' * (n * P.pow x (n + -1))) v0 u0 w0 ev (by
      linear_combination -(n * P.pow x (n + -1)) * q2)
    linear_combination -(p + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p = y1 at *
    generalize (a1' + b1' * P.pow x n) ^ j = y2 at *
    generalize (a2' + b2' * P.pow x n) ^ j = y3 at *
    field_simp

theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads], fun E _ => rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc hx ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "c" = c, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
  have hX := (InterpretationLaws.realWithHeads E).pow_two_mul dx
  have ev : a1' * a2' + b1' * b2' * (PowerExtension.realWithHeads E).pow x (2 * n) =
      (a1' + b1' * (PowerExtension.realWithHeads E).pow x n) * (a2' + b2' * (PowerExtension.realWithHeads E).pow x n) :=
      by
    rw [hX]
    linear_combination -(PowerExtension.realWithHeads E).pow x n * q2
  rw [ev]
  exact powDefined_mul_real (E := E) (show (PowerExtension.realWithHeads E).powDefined
      (a1' + b1' * (PowerExtension.realWithHeads E).pow x n) p by grind)
    (show (PowerExtension.realWithHeads E).powDefined (a2' + b2' * (PowerExtension.realWithHeads E).pow x n) p by grind)

theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.body rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hn : ∀ᶠ v in nhds t, (PowerExtension.complexWithHeads E).powDefined v (env "n") := hF.mono fun v hv =>
      by
    slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hv
    grind
  exact ⟨(hF.and hn).mono fun v hv => by
      obtain ⟨hv, h1⟩ := hv
      have h2 := (InterpretationLaws.complexWithHeads E).pow_two_mul h1
      have h3 := ((InterpretationLaws.complexWithHeads E).alg.mul_int v _ 2 h1).1
      rw [show env "n" * ((2 : ℤ) : ℂ) = 2 * env "n" by push_cast; ring] at h3
      slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := env "n") (env "a1" * env "a2") (b := 0)
        (c := env "b1" * env "b2")
        (by simp_all) (.inr (by grind)) hn).congr fun v => by
      slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads]) rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
