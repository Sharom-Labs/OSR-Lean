module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public noncomputable section

/-! # Reciprocal binomial normalization with a stationary normalized base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized base may be constant if its value avoids the cut. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase : CalculusRule := { rubi01_02_03_03Rule056TwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:46"
  conditions := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions.take 3 ++
    [.or (.ne (.var "a") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

private theorem stationary_reciprocal_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.conditions rubi01_02_03_03Rule056TwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.app2 .mul (.int 2) (.var "n"))
        (.var "p"))), ((.app2 .add (.var "c") (.app2 .mul (.var "a")
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.conditions F' rubi01_02_03_03Rule056TwoBinomialPowersRewriting.result rubi01_02_03_03Rule056TwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] at hc
  slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "mn2" = mn2, env "n" = n, env
      "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, -⟩ := hc
  subst hj1
  obtain rfl : ((-2) * n) = mn2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (((2 * n) * p)) (P.pow x (((2 * n) * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-2)).congr (b := ((-2) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (((a0.zpow L j1).zpow L (-2)).add L a1).congr
      (b := ((2 * n) * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (-1)).congr (b := (((-2) * n) * p)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).congr
      (b := (((-2) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((c + (a * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((c + (a * P.pow (x) ((2 * n))))) (p)
      (P.pow ((c + (a * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (a + (c * P.pow (x) (((-2) * n)))) = P.pow x (((-2) * n)) *
      ((c + (a * P.pow (x) ((2 * n))))) := by
    simp only [w2, w3, w4, w5, w6, w7]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x (((2 * n) * p)) = y1 at *
    field_simp
    ring
  have u00 : PowerEquals P ((a + (c * P.pow (x) (((-2) * n))))) (p)
      (P.pow ((a + (c * P.pow (x) (((-2) * n))))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((c * (((-2) * n) * P.pow x (((-2) * n) + -1)))) *
      ((a + (c * P.pow (x) (((-2) * n)))))⁻¹ = ((((-1) * 2) * n)) * x⁻¹ +
      ((a * ((2 * n) * P.pow x ((2 * n) + -1)))) * ((c + (a * P.pow (x) ((2 * n)))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w2, w3, w4, w5, w6, w7]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x (((2 * n) * p)) = y1 at *
    field_simp
    ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * P.pow (x) (((-2) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (c + (a * P.pow (x) ((2 * n)))) = v0b at *
    simp only [w2, w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x (((2 * n) * p)) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    field_simp

private theorem stationary_reciprocal_thin (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.conditions rubi01_02_03_03Rule056TwoBinomialPowersRewriting.body rubi01_02_03_03Rule056TwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF e he => ?_
  have hc' := hc _ (List.mem_of_getLast? (l := rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.conditions) rfl)
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hmn := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hn' : 2 * env "n" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
  have hmn' : env "mn2" = -2 * env "n" := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hmn
  have L := InterpretationLaws.complexWithHeads E
  have hpow : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (2 * env "n") := by
    filter_upwards [hF] with v hv
    slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hv
    have hp : (PowerExtension.complexWithHeads E).powDefined v (-2 * env "n") := by
      rw [← hmn']; exact hv.2.1
    exact (((PowerEquals.self hp).zpow L (-1)).congr (by push_cast; ring)).1
  simp only [rubi01_02_03_03Rule056TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun _ => trivial, .inl ((HasNonzeroDerivativeNear.var t).congr fun v => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting])⟩
  · refine ⟨hpow.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting]
      exact hv, ?_⟩
    by_cases ha : env "a" = 0
    · have hc := hc'.resolve_left (fun h => h.2.2 (by simpa [evalWithPowers] using ha))
      have hc' := (off_cut_of_offCutComplex (hE OSR.Heads.offCutComplex (by simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads]) _ rfl) hc).2
      exact .inr (.of_forall fun v => by simpa [evalWithPowers, Function.update, ha] using hc')
    · exact .inl ((((hasNonzeroDerivativeNear_power (E := E) hn' hpow).const_mul ha).const_add (env "c")).congr fun v => by
        slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting])


theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase_holds_off_all_cuts :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads .complex := by
  refine ⟨?_, fun E hE => ?_⟩
  · simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads, AllHeadsHaveMeaning, OSR.Heads.offCutComplex]
  · refine ⟨stationary_reciprocal_thin E hE, ?_⟩
    refine stationary_reciprocal_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.conditions
        rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.body rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.offCutComplex [] _ ?_)
    simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase, rubi01_02_03_03Rule056TwoBinomialPowersRewriting]

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase_holds_complex :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase.heads .complex :=
  .of_off_all_cuts (by decide) rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase_holds_off_all_cuts

/-- The normalized base is `2` at `a = 0`, including for `p = 1/3`. -/
theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fnDefined := fun _ _ => True
      pred := fun _ fs _ => match fs with
        | [u] => ∀ t, u.dom t ∧ u.val t ∈ Complex.slitPlane
        | _ => False }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k =>
      if k = "a" then 0 else if k = "c" then 2 else if k = "p" then 1 / 3 else if k = "mn2" then -2 else 1
    let r := rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    DefinedWithPowers I P (Function.update env "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  norm_num [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithStationaryNormalizedBase, rubi01_02_03_03Rule056TwoBinomialPowersRewriting,
    ConditionHoldsWithPowers, Condition.offCutComplex, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, HeadInterpretation.none,
    PowerExtension.complexWithHeads, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi
