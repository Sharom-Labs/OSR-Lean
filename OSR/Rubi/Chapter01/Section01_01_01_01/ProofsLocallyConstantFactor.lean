module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.1.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_01Rule029TwoXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule029TwoXPowersRewriting.conditions rubi01_01_01_01Rule029TwoXPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule029TwoXPowersRewriting.conditions F' rubi01_01_01_01Rule029TwoXPowersRewriting.result rubi01_01_01_01Rule029TwoXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule029TwoXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a0.add L a2).congr (b := (m + (n * p))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w4, w5]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (n))) (p) (P.pow ((a * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w4, w5, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule029TwoXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule029TwoXPowersRewriting.conditions rubi01_01_01_01Rule029TwoXPowersRewriting.body rubi01_01_01_01Rule029TwoXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule029TwoXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule029TwoXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule029TwoXPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule029TwoXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule029TwoXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule029TwoXPowersRewriting.heads rubi01_01_01_01Rule029TwoXPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule029TwoXPowersRewriting.heads]) rubi01_01_01_01Rule029TwoXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule029TwoXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule029TwoXPowersRewriting]))

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.conditions rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")), ((.var "x"), (.var "k")),
        ((.var "x"), (.app2 .mul (.var "k") (.var "r"))),
        ((.var "x"), (.app2 .mul (.var "m") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.conditions F' rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.result rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "k" = k, env "m" = m, env "n" = n, env "p" =
      p, env "q" = q, env "r" = r, env "u" = u at *
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (k) (P.pow x (k)) := ⟨by grind, rfl⟩
  have a3 : PowerEquals P x ((k * r)) (P.pow x ((k * r))) := ⟨by grind, rfl⟩
  have a4 : PowerEquals P x ((m * p)) (P.pow x ((m * p))) := ⟨by grind, rfl⟩
  have a5 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have na4 := a4.ne_zero L
  have na5 := a5.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((a3.add L a4).add L a5).congr (b := (((m * p) + (n * q)) + (k * r)))
      (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (m + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a2).congr (b := (k + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (m)) = (a) * P.pow x (m) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (m))) (p) (P.pow ((a * P.pow (x) (m))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d8 := u00.1
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((b * P.pow (x) (n))) (q) (P.pow ((b * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d9 := u10.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (c * P.pow (x) (k)) = (c) * P.pow x (k) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerEquals P ((c * P.pow (x) (k))) (r) (P.pow ((c * P.pow (x) (k))) (r)) :=
      ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have d10 := u20.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (m)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (c * P.pow (x) (k)) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 u2n ⊢
    try simp only [w4, w5, w6, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (k) = y2 at *
    try generalize P.pow x ((k * r)) = y3 at *
    try generalize P.pow x ((m * p)) = y4 at *
    try generalize P.pow x ((n * q)) = y5 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (r) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.conditions rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.body rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.heads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.heads]) rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting]))

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.heads rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.conditions rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "m") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.conditions F' rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.result rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  generalize I.ext.fn "k1" [q] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩⟩ := hc
  subst hj1
  subst hj2
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((m * p)) (P.pow x ((m * p))) := ⟨by grind, rfl⟩
  have a3 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (((a2.add L a3).add L ((a0.zpow L j1).zpow L (-1))).add L
      ((a1.zpow L j2).zpow L (-1))).congr (b := ((m * (p + ((-1) * ((j1 : ℤ) : 𝕜)))) +
      (n * (q + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a2.add L a3).congr (b := ((m * p) + (n * q))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (m + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (m)) = (a) * P.pow x (m) := by
    try simp only [w3, w4, w5, w6]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((m * p)) = y2 at *
    all_goals try generalize P.pow x ((n * q)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (m))) (p) (P.pow ((a * P.pow (x) (m))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d7 := u00.1
  obtain ⟨d8, w8⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w3, w4, w5, w6]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((m * p)) = y2 at *
    all_goals try generalize P.pow x ((n * q)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((b * P.pow (x) (n))) (q) (P.pow ((b * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d9 := u10.1
  obtain ⟨d10, w10⟩ := (u10.add L ((PowerEquals.int L u1n j2).zpow L (-1))).congr
      (b := (q + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c101 := L.pow.int_defined (a) j1 (by simp_all)
  have c102 := L.pow.int_defined (b) j2 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (m)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w8 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w10 ⊢
    try simp only [w3, w4, w5, w6, w8, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w3, w4, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((m * p)) = y2 at *
    try generalize P.pow x ((n * q)) = y3 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.conditions rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.body rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.heads rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.heads]) rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting]))

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.conditions rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "m") (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.conditions F' rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.result rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((m * n)) (P.pow x ((m * n))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (m + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w2, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((m * n)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (n))) (m) (P.pow ((a * P.pow (x) (n))) (m)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (a) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    try simp only [w2, w4, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((m * n)) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.conditions rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.body rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting] at hc'
  simp only [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.heads rubi01_01_01_01Rule040FunctionTimesXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.heads]) rubi01_01_01_01Rule040FunctionTimesXPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule040FunctionTimesXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting]))

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.conditions rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "j") (.var "q"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "k") (.var "r")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.conditions F' rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.result rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "i" = i, env "j" = j, env "k" =
      k, env "m" = m, env "p" = p, env "q" = q, env "r" = r, env "u" = u at *
  have a0 : PowerEquals P x (i) (P.pow x (i)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (k) (P.pow x (k)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (i + (-1)))
      (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a2).congr (b := (k + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (i)) = (b) * P.pow x (i) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * P.pow (x) (i))) (p) (P.pow ((b * P.pow (x) (i))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d7 := u00.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (c * P.pow (x) (j)) = (c) * P.pow x (j) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((c * P.pow (x) (j))) (q) (P.pow ((c * P.pow (x) (j))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d8 := u10.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (d * P.pow (x) (k)) = (d) * P.pow x (k) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerEquals P ((d * P.pow (x) (k))) (r) (P.pow ((d * P.pow (x) (k))) (r)) :=
      ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have d9 := u20.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  have e3 : (a * x) = (a) * x := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u30 : PowerEquals P ((a * x)) (m) (P.pow ((a * x)) (m)) := ⟨by grind, rfl⟩
  have u3n := L.pow.ne_zero _ _ u30.1
  have nu30 := u30.ne_zero L
  have u31 : PowerEquals P ((a * x)) ((i * p)) (P.pow ((a * x)) ((i * p))) := ⟨by grind, rfl⟩
  have nu31 := u31.ne_zero L
  have u32 : PowerEquals P ((a * x)) ((j * q)) (P.pow ((a * x)) ((j * q))) := ⟨by grind, rfl⟩
  have nu32 := u32.ne_zero L
  have u33 : PowerEquals P ((a * x)) ((k * r)) (P.pow ((a * x)) ((k * r))) := ⟨by grind, rfl⟩
  have nu33 := u33.ne_zero L
  have d10 := u30.1
  obtain ⟨d11, w11⟩ := ((u31.add L u32).add L u33).congr (b := (((i * p) + (j * q)) + (k * r)))
      (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((u30.add L u31).add L u32).add L u33).congr
      (b := (((m + (i * p)) + (j * q)) + (k * r))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u3n (by rw [e3]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (i)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c * P.pow (x) (j)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (d * P.pow (x) (k)) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 u2n ⊢
    obtain ⟨u3b, hu3⟩ : ∃ u, u = (a * x) := ⟨_, rfl⟩
    have f3 := hu3.trans e3
    simp only [← hu3] at nu30 nu31 nu32 nu33 u3n w11 w12 ⊢
    try simp only [w4, w5, w6, w11, w12, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (i) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (k) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (r) = yv2 at *
    try generalize P.pow u3b (m) = yv3 at *
    try generalize P.pow u3b ((i * p)) = yv4 at *
    try generalize P.pow u3b ((j * q)) = yv5 at *
    try generalize P.pow u3b ((k * r)) = yv6 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.conditions rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.body rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "a")) (by
      have h := hF.self_of_nhds
      slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting] at h
      exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _
        (show (PowerExtension.complexWithHeads E).powDefined ((env "a") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.heads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.heads]) rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting]))

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.heads rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.conditions rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "j") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.conditions F' rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.result rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "i" = i, env "j" = j, env "m" = m, env "p" =
      p, env "q" = q, env "u" = u at *
  have a0 : PowerEquals P x (i) (P.pow x (i)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (i + (-1)))
      (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (j + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (i)) = (b) * P.pow x (i) := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * P.pow (x) (i))) (p) (P.pow ((b * P.pow (x) (i))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (c * P.pow (x) (j)) = (c) * P.pow x (j) := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((c * P.pow (x) (j))) (q) (P.pow ((c * P.pow (x) (j))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d6 := u10.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (a * x) = (a) * x := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerEquals P ((a * x)) (m) (P.pow ((a * x)) (m)) := ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have u21 : PowerEquals P ((a * x)) ((i * p)) (P.pow ((a * x)) ((i * p))) := ⟨by grind, rfl⟩
  have nu21 := u21.ne_zero L
  have u22 : PowerEquals P ((a * x)) ((j * q)) (P.pow ((a * x)) ((j * q))) := ⟨by grind, rfl⟩
  have nu22 := u22.ne_zero L
  have d7 := u20.1
  obtain ⟨d8, w8⟩ := (u21.add L u22).congr (b := ((i * p) + (j * q))) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((u20.add L u21).add L u22).congr (b := ((m + (i * p)) + (j * q)))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (i)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c * P.pow (x) (j)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (a * x) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 nu21 nu22 u2n w8 w9 ⊢
    try simp only [w3, w4, w8, w9, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (i) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (m) = yv2 at *
    try generalize P.pow u2b ((i * p)) = yv3 at *
    try generalize P.pow u2b ((j * q)) = yv4 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.conditions rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.body rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "a")) (by
      have h := hF.self_of_nhds
      slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting] at h
      exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _
        (show (PowerExtension.complexWithHeads E).powDefined ((env "a") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.heads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.heads]) rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting]))

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.heads rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting_holds_off_all_cuts

theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.conditions rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.conditions F' rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.result rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q4, q2, q3⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hm : P.powDefined (a * x) m := by grind
  have hi : P.powDefined x i := by grind
  have hb : P.powDefined (b * P.pow x i) p := by grind
  have ax0 := L.pow.ne_zero _ _ hz
  have x0 := right_ne_zero_of_mul ax0
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hb hb (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.mul_int x i j hi
  obtain ⟨l, hl⟩ := q4
  subst hl
  have ei : (l : 𝕜) * (j : 𝕜) = ((l * j : ℤ) : 𝕜) := by push_cast; rfl
  have m3 := L.pow.int_defined a (l * j) q2
  obtain ⟨m4, g4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-(l * j)) (l * (p + -1 * j)) hz hz (by push_cast; ring)
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hm hz
  have m6 := L.pow.int_defined b j q3
  refine ⟨by grind, by grind, by ring, ?_⟩
  have n1 := L.pow_ne hz
  have n2 := zpow_ne_zero j q3
  have n3 := zpow_ne_zero (l * j) q2
  have n4 := zpow_ne_zero (l * j) x0
  rw [g1, g4, g5, ei, L.pow.pow_int, L.pow.pow_int]
  simp only [L.pow.pow_int, zpow_neg, zpow_zero, zpow_one, mul_one, mul_zpow, ← zpow_mul]
  generalize P.pow (a * x) (l * p) = y1 at *
  generalize a ^ (l * j) = y2 at *
  generalize x ^ (l * j) = y3 at *
  generalize b ^ j = y4 at *
  field_simp

theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.conditions rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.body rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting] at hc'
  simp only [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "a")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.heads rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.heads]) rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting]))

end OSR.Rubi
