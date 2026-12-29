module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicBinomialLinearFractionsOverC
public import OSR.Toolkit.BranchCuts
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules054To063OfSumOfXPowerAndSqrtBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialLinearFractions
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# Linear fractions with the principal constant cube root

The constant cube root of `b` need not avoid the negative real axis.
The derivative and variation arguments use its cube and nonvanishing;
all varying roots and inverse functions retain their written cuts.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

local notation "J" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" E => PowerExtension.complexWithHeads E

theorem hasValueOffCuts_listed {E : HeadInterpretation ℂ} {ρ : String → ℂ} {F : Expr} {es : List Expr}
    (hv : ∀ e ∈ es, e.variesWith ["x"] = true)
    (h : HasValueOffCuts (J E) (Q E) .complex ["x"] ρ (undefinedOnBranchCutsOf F es)) :
    HasValueOffCuts (J E) (Q E) .complex ["x"] ρ F ∧
      ∀ e ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] ρ e ∧
        evalWithPowers (J E) (Q E) ρ e ∈ Complex.slitPlane := by
  induction es with
  | nil => exact ⟨h, by simp⟩
  | cons e es ih =>
    have he := hv e (List.mem_cons_self ..)
    simp only [undefinedOnBranchCutsOf, HasValueOffCuts, he, true_and, Expr.closed, Bool.false_and,
      false_or, evalWithPowers] at h
    obtain ⟨hF, h'⟩ := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha)) h.1
    refine ⟨hF, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · have hp := h.2.2.2.resolve_left fun ⟨_, k, hk, _⟩ => two_inv_ne_int k (by
        simpa [one_div] using (intValue?_eq_some_iff _ _).1 hk)
      exact ⟨h.2.1, hp.resolve_right fun ⟨_, k, hk⟩ => two_inv_ne_int k (by simpa [one_div] using hk)⟩
    · exact h' a ha

theorem principal_cuts_of_varying {E : HeadInterpretation ℂ} (env : String → ℂ) {F : Expr}
    {es : List Expr} (h : ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F) →
      ∀ e ∈ es, (∀ᶠ v in 𝓝[≠] t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e) ∧
        HasNonzeroDerivativeNear t (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) e)) :
    ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F ∧
        ∀ e ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e ∧
          evalWithPowers (J E) (Q E) (Function.update env "x" v) e ∈ Complex.slitPlane := by
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 (ht.mono fun v hv => ⟨hv, by simp⟩)).frequently
  | cons e es ih =>
    intro t ht
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s, hsU, hs⟩ := frequently_nhds_iff.1 (ih (fun t hF a ha => h t hF a (List.mem_cons_of_mem _ ha)) t ht) U hU hUo
    obtain ⟨hd, f', hf⟩ := h s (hs.mono fun _ hv => hv.1) e List.mem_cons_self
    have h1 : ∀ᶠ p in 𝓝[≠] s, p ∈ U ∧ (∀ᶠ v in 𝓝 p, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F ∧
        ∀ a ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) a ∧
          evalWithPowers (J E) (Q E) (Function.update env "x" v) a ∈ Complex.slitPlane) ∧
        ∀ᶠ v in 𝓝 p, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e ∧
          HasDerivAt (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hsU), nhdsWithin_le_nhds (eventually_eventually_nhds.2 hs),
        eventually_eventually_nhdsWithin.2 (hd.and hf), self_mem_nhdsWithin] with p h2 h3 h4 h5
      rw [isOpen_compl_singleton.nhdsWithin_eq h5] at h4
      exact ⟨h2, h3, h4⟩
    obtain ⟨p, hpU, hpF, hp⟩ := h1.exists
    obtain ⟨q, hq, hqU, hqF, hqd⟩ := (HasNonzeroDerivativeNear.frequently_slitPlane
      ⟨f', (hp.mono fun _ hv => hv.2).filter_mono nhdsWithin_le_nhds⟩ |>.and_eventually
        (Filter.Eventually.and (hUo.mem_nhds hpU) ((eventually_eventually_nhds.2 hpF).and (eventually_eventually_nhds.2 hp)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqF, hqd] with v h4 h5 h6
    exact ⟨h5.1, fun a ha => (List.mem_cons.1 ha).elim (fun eq => eq ▸ ⟨h6.1, h4⟩) (h5.2 a)⟩

/-- Keep the printed cubic fraction and its varying cuts, with the principal cube root of `b`. -/
def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot : CalculusRule :=
  { rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate with
    id := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "WithPrincipalCubeRoot"
    conditions := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions
    description := "The written cubic fraction with the principal constant cube root and the original varying cuts" }

def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads : List HeadSemantics := []

private theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_thin (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ c ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues (J E) (Q E) .complex env c) :
    ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v)
        (undefinedOnBranchCutsOf rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex) := by
  intro t ht
  refine (principal_cuts_of_varying env (es := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex) ?_ t ht).mono fun _ h =>
    h.mono fun _ hv => hasValueOffCuts_undefinedOnBranchCutsOf hv.1 hv.2
  intro t hF e he
  simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, c0, d0, a0, b0⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have hk2 : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := Complex.cpow_ofNat_inv_pow _ 3
  have k0 : (2 : ℂ) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have h : env "b" * env "c" ^ 3 + env "a" * env "d" ^ 3 = 0 := by linear_combination hc
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 3 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3⟩ := linear_reciprocal_cubic_root_varies hF complex_sqrt_three_sq hq hk2 h q0 a0 c0 d0
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]); norm_num
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self])

/-- The derivative only depends on the cube of the stationary root. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_holds_complex :
    rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.HoldsForAllExponentsWithHeads rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads], fun E _ => ⟨?_, ?_, ?_⟩⟩
  · intro _ env hc t hF
    exact rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_thin E env hc t hF
  · intro env hc t hF e he
    cases he
  · simp only [CalculusRule.HoldsOnDomain, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, undefinedAtZerosOf]
    intro env hc t ht
    have hv : ∀ e ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex, e.variesWith ["x"] = true := by decide +revert
    have hh := ht.mono fun _ h => hasValueOffCuts_listed hv h
    have hF := hh.mono fun _ h => h.1
    have hC := hh.mono fun _ h => h.2
    clear ht hh
    simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons,
      List.any_nil, List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, String.reduceBEq,
      Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF hC ⊢
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    read_rule at hc hF hC ⊢
    obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
    have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
    have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
    obtain ⟨hc, c0, d0, a0, b0⟩ := hc
    have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
    have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
    have r0 := complex_sqrt_three_ne_zero
    have hk2 : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := Complex.cpow_ofNat_inv_pow _ 3
    have k0 : (2 : ℂ) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
    have h : env "b" * env "c" ^ 3 + env "a" * env "d" ^ 3 = 0 := by linear_combination hc
    refine ⟨hC.mono fun v h' => ?_, ?_⟩
    · have p4 (p : ℂ) : (PowerExtension.complexWithHeads E).powDefined 2 p := .inl two_mem_slitPlane
      have hu := h'.2.2.1.2
      have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
      simp only [two_cpow_four_thirds_and_seven_thirds.1, two_cpow_four_thirds_and_seven_thirds.2, p4, h'.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2,
        k0, b0, q0, r0, eq_self, d0, c0, w0, hu, OfNat.ofNat_ne_zero, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]; norm_num
    · have h' := hC.self_of_nhds
      have D := hasDerivAt_complex_linear_reciprocal_cubic_root h'.2.2.1.2 complex_sqrt_three_sq hq hk2 h q0 c0 d0 h'.1.2 h'.2.1 h'.2.2.2
      simpa only [two_cpow_four_thirds_and_seven_thirds.1, two_cpow_four_thirds_and_seven_thirds.2] using D

/-- Negative `b` is admitted; at `x = i/2` the varying cubic avoids the cut. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then (1) else if k = "b" ∨ k = "e" then -1 else 1
    (∀ c ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
        (Function.update env "x" (Complex.I / 2)) rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body := by
  have hQ : ((1 : ℂ) + -(Complex.I / 2 * (Complex.I / 2) * (Complex.I / 2))) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hN := Complex.slitPlane_ne_zero hQ
  norm_num [hQ, hN, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_neg_one, intValue_complex_three,
    complexWithHeads_powDefined_third_iff, complexWithHeads_powDefined_two_thirds_iff,
    pow_succ]
  exact Or.inr (Or.inr ⟨by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.div_ofNat_re] at h', -1, by norm_num⟩)

end OSR.Rubi
