module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.SquareRootCalc

@[expose] public section
noncomputable section

/-! # Stationary coefficients in the Gauss quadratic charts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- A chart using the written Gauss or elliptic arguments even when a quadratic factor is constant. -/
def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients : CalculusRule := { rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm with
  id := "integration.rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31"
  conditions := [.eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.heads : List HeadSemantics := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads

theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.heads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.heads, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads, Heads.hypergeometric2F1], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := SquareRootLaws.complex E
  have H := Hypergeometric2F1DerivativeLaws.complex (E := E) (l := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.heads) (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.heads, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hpq : ∀ {env : String → ℂ}, (∀ c ∈ rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) → ∃ n : ℤ, env "p" = n ∧ env "q" = -n - 1 - 1 / 2 := by
    intro env hcs
    obtain ⟨-, n, hn⟩ := hcs (.int (.var "p")) (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    have hn : env "p" = n := (intValue?_eq_some_iff _ _).1 hn
    have h2 := hcs (rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.conditions[0]) (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    simp only [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.getElem_cons_succ, List.getElem_cons_zero,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero] at h2
    exact ⟨n, hn, by linear_combination (1 / 2) * h2.2.2 - hn⟩
  have key : ∀ (env : String → ℂ) (n : ℤ) (v : ℂ), env "p" = n → env "q" = -n - 1 - 1 / 2 →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.body →
      env "a" + env "b" * v ^ 2 ≠ 0 ∧ env "c" + env "d" * v ^ 2 ∈ Complex.slitPlane := by
    intro env n v hn hq hv
    simp only [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Int.cast_ofNat, K.pow_two, Expr.closed,
      Bool.false_eq_true, false_and, false_or] at hv
    refine ⟨K.ne_zero _ _ hv.1.2.2, ?_⟩
    refine hv.2.2.2.resolve_right fun h => ?_
    obtain ⟨-, k, hk⟩ := h
    rw [hq] at hk
    exact one_half_ne_int (𝕜 := ℂ) (-n - 1 - k) (by push_cast; linear_combination -hk)
  refine ⟨show BranchCutsAreThin _ _ "x" rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.conditions rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.body _ from
      ?_,
    show AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.conditions (undefinedOnBranchCutsOf rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.body _) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.result from
      antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩
  · intro env hcs t hF
    have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    obtain ⟨n, hn, hq⟩ := hpq hcs
    have hC := hF.mono fun v hv =>
      Complex.slitPlane_ne_zero (key env n v hn hq hv).2
    by_cases h : env "b" * env "c" + -(env "a" * env "d") = 0
    · apply (eventually_eventually_nhds.2 ?_).frequently
      filter_upwards [hF, hC] with v hv hvC
      apply (definedWithPowers_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane _ _).2
      refine ⟨hv, fun e he => ?_⟩
      obtain rfl := List.mem_singleton.1 he
      simp [DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, ha, hvC]
      have hval : env "c" * (env "a" + env "b" * v ^ 2) *
          ((env "c" + env "d" * v ^ 2)⁻¹ * (env "a")⁻¹) = 1 := by
        rw [show env "c" * (env "a" + env "b" * v ^ 2) =
            env "a" * (env "c" + env "d" * v ^ 2) by linear_combination v ^ 2 * h,
          mul_assoc, ← mul_assoc (env "c" + env "d" * v ^ 2), mul_inv_cancel₀ hvC, one_mul, mul_inv_cancel₀ ha]
      rw [hval]
      exact Complex.one_mem_slitPlane
    · let e := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.offCutComplex.head!
      let g := fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e
      have he : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" v) e :=
        hC.mono fun v hv => by simp [e, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients,
          rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, ha, hv]
      have nz : HasNonzeroDerivativeNear t g := (HasNonzeroDerivativeNear.quadratic_ratio ha hc h hC).congr fun v => by
        simp [g, e, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients,
          rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, evalWithPowers, K.pow_two, K.pow_neg_one]
      obtain ⟨g', hg⟩ := nz
      apply frequently_frequently_nhds.1
      refine (Filter.Eventually.frequently (f := 𝓝[≠] t) ?_).filter_mono nhdsWithin_le_nhds
      filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 (hF.and he)),
        eventually_eventually_nhdsWithin.2 hg, self_mem_nhdsWithin] with s hs hgs hst
      rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hgs
      refine ((frequently_mem_slitPlane_of_hasDerivAt hgs.self_of_nhds.1 hgs.self_of_nhds.2).and_eventually
        ((eventually_eventually_nhds.2 hs).and (hgs.mono fun v hv => hv.1.continuousAt))).mono fun v hv => ?_
      filter_upwards [hv.2.1, hv.2.2.eventually (Complex.isOpen_slitPlane.mem_nhds hv.1)] with w hw1 hw2
      apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
      exact ⟨hw1.1, fun y hy => by
        obtain rfl := List.mem_singleton.1 hy
        exact ⟨hw1.2, hw2⟩⟩
  · have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm])
    obtain ⟨n, hn, hq⟩ := hpq hcs
    let A := fun v : ℂ => env "a" + env "b" * v ^ 2
    let C := fun v : ℂ => env "c" + env "d" * v ^ 2
    let z := fun v : ℂ => -(env "b" * env "c" + -(env "a" * env "d")) * v ^ 2 * (env "a" * C v)⁻¹
    have hz1 : ∀ v, C v ≠ 0 → 1 - z v = env "c" * A v * (env "a" * C v)⁻¹ := fun v hv => by
      have hv' : env "c" + env "d" * v ^ 2 ≠ 0 := hv
      simp only [z, A, C]
      field_simp
      ring
    have hall : ∀ᶠ v in 𝓝 t, A v ≠ 0 ∧ C v ∈ Complex.slitPlane ∧ 1 - z v ∈ Complex.slitPlane :=
      hF.mono fun v hv => by
        obtain ⟨h1, h2⟩ := key env n v hn hq hv.1
        have h3 := (hv.2 _ (List.mem_singleton.2 rfl)).2
        refine ⟨h1, h2, ?_⟩
        rw [hz1 v (Complex.slitPlane_ne_zero h2)]
        simpa [evalWithPowers, K.pow_two, K.pow_neg_one] using h3
    obtain ⟨hA0, hC, hz⟩ := hall.self_of_nhds
    have hC0 := Complex.slitPlane_ne_zero hC
    have hz0 := Complex.slitPlane_ne_zero hz
    have e3 : (3 : ℂ) * 2⁻¹ = 1 / 2 + 1 := by norm_num
    have hb : ¬IsNonpositiveInteger (1 / 2 : ℂ) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by norm_num)
    obtain ⟨F', d1, d2⟩ := H.deriv (-env "p") (1 / 2) (z t) hb (Or.inl hz)
    let rt := fun u : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).root u 2
    have rdef : ∀ u ∈ Complex.slitPlane, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2 := fun u hu => by
      exact ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), Or.inl hu⟩
    have sC : rt (C t) ^ 2 = C t := R.sq _ (rdef _ hC)
    have nC : rt (C t) ≠ 0 := fun e => hC0 (by rw [← sC, e]; ring)
    have dC : HasDerivAt C (env "d" * (2 * t)) t := by
      exact ((((hasDerivAt_id' t).fun_pow 2).const_mul (env "d")).const_add (env "c")).congr_deriv
        (by simp)
    have dz : HasDerivAt z (-(env "b" * env "c" + -(env "a" * env "d")) * (2 * env "c" * t) *
        (env "a" * C t ^ 2)⁻¹) t := by
      refine ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_mul ((dC.const_mul (env "a")).fun_inv
        (mul_ne_zero ha hC0))).congr_deriv ?_
      have hv' : env "c" + env "d" * t ^ 2 ≠ 0 := hC0
      simp only [C]
      field_simp
      ring
    have hres : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.result = env "a" ^ n * v * (env "c" ^ (n + 1) *
          rt (C v))⁻¹ * OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z v) := fun v => by
      have p1 : (PowerExtension.complexWithHeads E).pow (env "a") (env "p") = env "a" ^ n := by
        rw [hn]; exact Complex.cpow_intCast _ _
      have p2 : (PowerExtension.complexWithHeads E).pow (env "c") (env "p" + 1) = env "c" ^ (n + 1) := by
        rw [hn, show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
        exact Complex.cpow_intCast _ _
      have q1 : (1 : ℂ) * 2⁻¹ = 1 / 2 := by norm_num
      have q2 : -1 * env "p" = -env "p" := by ring
      have q4 : -1 * (env "b" * env "c" + -1 * env "a" * env "d") * v ^ 2 *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹ = z v := by simp only [z, C]; ring
      rw [H.symm _ _ _ _ (Or.inl rfl)]
      simp only [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers, H.head, Function.update_self, ne_eq, String.reduceEq,
        not_false_eq_true, Function.update_of_ne, K.pow_two, K.pow_neg_one, Int.cast_ofNat,
        Int.cast_neg, Int.cast_one]
      rw [p1, p2, q1, q2, e3, q4]
    refine ⟨hall.mono fun v hv => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hv
      have h2' := Complex.slitPlane_ne_zero h2
      have q2 : -1 * env "p" = -env "p" := by ring
      have q4 : -1 * (env "b" * env "c" + -1 * env "a" * env "d") * v ^ 2 *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹ = z v := by simp only [z, C]; ring
      have q1 : (1 : ℂ) * 2⁻¹ = 1 / 2 := by norm_num
      have w1 : (PowerExtension.complexWithHeads E).powDefined (env "a") (env "p") := Or.inr ⟨ha, n, hn⟩
      have w2 : (PowerExtension.complexWithHeads E).powDefined (env "c") (env "p" + 1) :=
        Or.inr ⟨hc, n + 1, by rw [hn]; push_cast; ring⟩
      have w3 : (PowerExtension.complexWithHeads E).pow (env "c") (env "p" + 1) ≠ 0 := fun h =>
        hc ((Complex.cpow_eq_zero_iff _ _).1 h).1
      have w4 : (FieldInterpretation.complex.withHeadInterpretation E).root (C v) 2 ≠ 0 := fun e => h2' (by
        rw [← R.sq _ (rdef _ h2), e]; ring)
      have w5 : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) (1 / 2)
          (-env "p") (1 / 2 + 1) (z v) := Or.inr ⟨rfl, hb, Or.inl h3⟩
      have w6 : env "c" + env "d" * v ^ 2 ≠ 0 := h2'
      simp only [one_div] at w5
      have w7 := rdef _ h2
      simp only [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.dom, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, K.pow_two,
        K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, q1, q2, e3, q4]
      simp [Expr.closed, w1, w2, w3, w4, w5, w6, w7, ha, C]
    · have d3 := (((hasDerivAt_id' t).const_mul (env "a" ^ n)).fun_mul
        ((((R.deriv _ (rdef _ hC) hC0).comp t dC).const_mul (env "c" ^ (n + 1))).fun_inv
          (mul_ne_zero (zpow_ne_zero _ hc) nC))).fun_mul (d1.comp t dz)
      refine (d3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall hres)
      have b1 : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" t) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.body = A t ^ n * (C t ^ n * C t * rt (C t))⁻¹ := by
        have p1 : A t ^ env "p" = A t ^ n := by rw [hn]; exact Complex.cpow_intCast _ _
        have p2 : C t ^ env "q" = (C t ^ n * C t * rt (C t))⁻¹ := by
          rw [hq, Complex.cpow_sub _ _ hC0, Complex.cpow_sub _ _ hC0, Complex.cpow_neg,
            Complex.cpow_intCast, Complex.cpow_one]
          have : C t ^ (1 / 2 : ℂ) = rt (C t) := by
            simp [rt, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ComplexFunctions.sqrt]
          rw [this]
          field_simp
        rw [← p1, ← p2]
        simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, evalWithPowers, K.pow_two, PowerExtension.complexWithHeads, A, C]
      have b2 : z t * F' + 1 / 2 * OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z t) =
          1 / 2 * (env "c" ^ n * A t ^ n * (env "a" ^ n * C t ^ n)⁻¹) := by
        rw [d2, neg_neg, hn]
        congr 1
        change (1 - z t) ^ (n : ℂ) = _
        rw [Complex.cpow_intCast, hz1 t hC0, mul_zpow, mul_zpow, inv_zpow, mul_zpow]
      have b3 : -(env "b" * env "c" + -(env "a" * env "d")) * (2 * env "c" * t) *
          (env "a" * C t ^ 2)⁻¹ * t = 2 * env "c" * z t * (C t)⁻¹ := by
        simp only [z]
        field_simp
      have b4 : env "d" * t ^ 2 = C t - env "c" := by simp only [C]; ring
      rw [b1, zpow_add_one₀ hc]
      have nan := zpow_ne_zero n ha
      have ncn := zpow_ne_zero n hc
      have nCn := zpow_ne_zero n hC0
      simp only [Function.comp_apply]
      generalize OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z t) = F at *
      change (env "a" ^ n * 1 * (env "c" ^ n * env "c" * rt (C t))⁻¹ + env "a" ^ n * t *
        (-(env "c" ^ n * env "c" * (2⁻¹ * (rt (C t))⁻¹ * (env "d" * (2 * t)))) /
          (env "c" ^ n * env "c" * rt (C t)) ^ 2)) * F + env "a" ^ n * t *
            (env "c" ^ n * env "c" * rt (C t))⁻¹ * (F' * (-(env "b" * env "c" +
              -(env "a" * env "d")) * (2 * env "c" * t) * (env "a" * C t ^ 2)⁻¹)) = _
      calc _ = env "a" ^ n * (env "c" ^ n * env "c" * rt (C t))⁻¹ * (F * (1 - env "d" * t ^ 2 *
            (rt (C t) ^ 2)⁻¹) + F' * (-(env "b" * env "c" + -(env "a" * env "d")) *
              (2 * env "c" * t) * (env "a" * C t ^ 2)⁻¹ * t)) := by
              field_simp
              ring
        _ = env "a" ^ n * (env "c" ^ n * env "c" * rt (C t))⁻¹ * (2 * env "c" * (C t)⁻¹ *
            (z t * F' + 1 / 2 * F)) := by
          rw [b3, b4, sC]
          field_simp
          ring
        _ = _ := by
          rw [b2]
          field_simp


theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients_instance_complex :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "p" then -1 else if k = "q" then -(1/2) else 1
    (∀ c ∈ rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients.body := by
  norm_num [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormWithStationaryCoefficients, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff,
    Real.rpow_neg_one, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

end OSR.Rubi
