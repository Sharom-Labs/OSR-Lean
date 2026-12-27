module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.1.2.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.conditions F' rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.result rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "p" = p, env "q" = q, env "r" = r at *
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + (2 * p))) (by push_cast; ring)
  have e0 : (g * x) = (g) * x := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x ((2 * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((g * x)) (m) (P.pow ((g * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d2 := u00.1
  have k_g : g ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x ((2 * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d3 := u10.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (g * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [w1, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x ((2 * p)) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    try generalize P.pow u1b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.body rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting] at hc'
  simp only [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting.heads]) rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting]))

end OSR.Rubi
