module

public import OSR.Rubi.Chapter09.Section09_03.ProofsRules040To042ByRewriting
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules043To049ByRewriting
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules044To065ByRewriting
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain

@[expose] public noncomputable section

/-! # Absolute-value factor rewrites with an arbitrary real shift -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_with_heads_one_pow {E : HeadInterpretation ℝ} (z : ℝ) :
    (PowerExtension.realWithHeads E).pow 1 z = 1 := Real.one_rpow _

/-- The factor of `(a v^m w^n z^q)^p` with absolute values: it is `|a|^p`. -/
private theorem abs_factor_for_real_shift {E : HeadInterpretation ℝ} {a m n q p e t : ℝ} {k : ℝ} {U V W Z : ℝ → ℝ} (he : e = p + -1 * k)
    (h : ∀ᶠ v in 𝓝 t, 0 < U v ∧ V v ≠ 0 ∧ W v ≠ 0 ∧ Z v ≠ 0 ∧ |U v| = |a| * |V v| ^ m * |W v| ^ n * |Z v| ^ q) :
    let A := (FieldInterpretation.real.withHeadInterpretation E).fn .abs
    let R := (PowerExtension.realWithHeads E).pow
    a ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined (U t) e ∧
      R (A (V t)) (m * e) * R (A (W t)) (n * e) * R (A (Z t)) (q * e) ≠ 0 ∧
      HasDerivAt (fun v => R (A a) k * R (U v) e *
        (R (A (V v)) (m * e) * R (A (W v)) (n * e) * R (A (Z v)) (q * e))⁻¹) 0 t ∧
      R (A a) k * R (U t) e * (R (A (V t)) (m * e) * R (A (W t)) (n * e) * R (A (Z t)) (q * e))⁻¹ *
        (R (A (V t)) (m * p) * R (A (W t)) (n * p) * R (A (Z t)) (q * p)) = R (U t) p := by
  intro A R
  obtain ⟨U0, V0, W0, Z0, hU⟩ := h.self_of_nhds
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [abs_zero, zero_mul, zero_mul, zero_mul, abs_eq_zero] at hU
    exact U0.ne' hU
  have D : ∀ v, V v ≠ 0 → W v ≠ 0 → Z v ≠ 0 → |V v| ^ (m * e) * |W v| ^ (n * e) * |Z v| ^ (q * e) ≠ 0 :=
    fun v h1 h2 h3 => by
      have := abs_pos.2 h1
      have := abs_pos.2 h2
      have := abs_pos.2 h3
      positivity
  have hc : ∀ᶠ v in 𝓝 t, |a| ^ k * U v ^ e * (|V v| ^ (m * e) * |W v| ^ (n * e) * |Z v| ^ (q * e))⁻¹ =
      |a| ^ p := h.mono fun v ⟨h0, h1, h2, h3, hv⟩ => by
    rw [rpow_eq_mul_abs_rpow_of_abs_eq h0 hv, show p = k + e by rw [he]; ring, Real.rpow_add (abs_pos.2 a0)]
    have := D v h1 h2 h3
    field_simp
  refine ⟨a0, .inl U0, D t V0 W0 Z0, (hasDerivAt_const t (|a| ^ p)).congr_of_eventuallyEq hc, ?_⟩
  change |a| ^ k * U t ^ e * (|V t| ^ (m * e) * |W t| ^ (n * e) * |Z t| ^ (q * e))⁻¹ *
    (|V t| ^ (m * p) * |W t| ^ (n * p) * |Z t| ^ (q * p)) = U t ^ p
  rw [hc.self_of_nhds, rpow_eq_mul_abs_rpow_of_abs_eq U0 hU]

def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:9"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, k0⟩ := hc
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) (env "n") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "z" [v]) (env "q")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v])
      (Z := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "z" [v]) (a := env "a") (m := env "m") (n := env "n") (q := env "q") (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl (hF.mono fun v ⟨_, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ := hF.self_of_nhds
      rw [mul_comm (env "p") (env "q")]
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, (abs_pow_real p3).1, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2, (abs_pow_real p3).2]⟩

def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:10"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, k0⟩ := hc
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) (env "n")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v])
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := env "n") (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl (hF.mono fun v ⟨_, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2]⟩

def rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:11"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm, rubi09_03Rule042FunctionTimesFunctionPowerRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, k0⟩ := hc
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun _ => 1)
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := 0) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl (hF.mono fun v ⟨_, ⟨d1, p1⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨d1, p1⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, one_ne_zero, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2]⟩

def rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:12"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm, rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, k0, b0⟩ := hc
    have split : ∀ v : ℝ, (PowerExtension.realWithHeads E).powDefined v (env "n") → (PowerExtension.realWithHeads E).powDefined v (-1 * env "n") ∧
        env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n") =
          env "b" * (PowerExtension.realWithHeads E).pow v (env "n") * (1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹) := fun v h => by
      obtain ⟨h1, h2⟩ := L.pow_neg_eq_inv_pow h (e := -1 * env "n") (by ring)
      have := L.alg.ne_zero _ _ h
      refine ⟨h1, ?_⟩
      rw [h2]
      field_simp
      ring
    have hB : ∀ᶠ v in 𝓝 t, 1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹ ≠ 0 :=
      hF.mono fun v ⟨u1, x1, hu⟩ h => L.pow.ne_zero _ _ hu (by rw [(split v x1).2, h, mul_zero])
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n"))
      (V := fun v => v) (W := fun v => 1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹)
      (Z := fun _ => 1) (a := env "b") (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl
      ((hF.and hB).mono fun v ⟨⟨u1, x1, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have w0 := hB.self_of_nhds
      obtain ⟨u1, x1, hu⟩ := hF.self_of_nhds
      have p2 := (split t x1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real x1).1 _
          | exact pa _ w0 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real x1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one]
      rw [(split v x1).2, abs_mul, abs_mul, (abs_pow_real x1).2]⟩

def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:13"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    have hB : ∀ᶠ v in 𝓝 t, env "b" + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n") ≠ 0 :=
      hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ h => L.pow.ne_zero _ _ hu (by
        rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, h, mul_zero])
    obtain ⟨hp, k0⟩ := hc
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (env "n"))
      (V := fun v => env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (W := fun v => env "b" + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n"))
      (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl
      ((hF.and hB).mono fun v ⟨⟨u1, ⟨x1, p1⟩, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, real_with_heads_one_pow] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have b0 := hB.self_of_nhds
      obtain ⟨u1, ⟨x1, p1⟩, hu⟩ := hF.self_of_nhds
      have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one, one_mul]
      rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, abs_mul, (abs_pow_real p1).2]⟩

def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift : CalculusRule :=
  { rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm with
    id := "integration.rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:14"
    conditions := [.nint (.var "p"),
    .defined (.fn "k" (.args [(.var "p")]))] }

noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift.heads : List HeadSemantics := []

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueFormWithRealShift, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    have hB : ∀ᶠ v in 𝓝 t, env "b" * (PowerExtension.realWithHeads E).pow v (env "m") + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n") ≠ 0 :=
      hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ h => L.pow.ne_zero _ _ hu (by
        rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, h, mul_zero])
    obtain ⟨hp, k0⟩ := hc
    have key := abs_factor_for_real_shift (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "m") * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (env "n"))
      (V := fun v => env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (W := fun v => env "b" * (PowerExtension.realWithHeads E).pow v (env "m") + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n"))
      (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) rfl
      ((hF.and hB).mono fun v ⟨⟨u1, ⟨xm, x1, p1⟩, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, real_with_heads_one_pow] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have b0 := hB.self_of_nhds
      obtain ⟨u1, ⟨xm, x1, p1⟩, hu⟩ := hF.self_of_nhds
      have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one, one_mul]
      rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, abs_mul, (abs_pow_real p1).2]⟩

end OSR.Rubi
