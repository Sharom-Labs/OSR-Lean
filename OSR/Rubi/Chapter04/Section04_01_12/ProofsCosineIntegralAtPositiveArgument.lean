module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules025To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # The cosine integral on its full real argument chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written cosine integral is defined on the open half-line where `d*x^n > 0`.
A positive `d` allows all nonzero orders. For negative `d` use the negative
half-line with an odd integer order. -/
def rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument : CalculusRule :=
  { rubi04_01_12Rule026CosOfXPowerOverXClosedForm with
    id := "integration.rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24"
    offCutReal := [.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))]
    conditions := [.ne (.var "d") (.int 0), .ne (.var "n") (.int 0),
      .or (.gt (.var "d") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))))] }

noncomputable def rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.heads : List HeadSemantics :=
  [Heads.cosIntegral]

private theorem positive_monomial_argument {d n : ℝ} (hd : d ≠ 0)
    (h : 0 < d ∨ ∃ k : ℤ, (n + -1) * (2 : ℝ)⁻¹ = k) (E : HeadInterpretation ℝ) :
    ∃ t : ℝ, ∀ᶠ v in 𝓝 t, RealPowerIsDefined v n ∧ 0 < d * v ^ n := by
  have K := PowerDerivativeLaws.realWithHeads E
  have witness (t : ℝ) (hp : RealPowerIsDefined t n) (hv : 0 < d * t ^ n) :
      ∀ᶠ v in 𝓝 t, RealPowerIsDefined v n ∧ 0 < d * v ^ n := by
    exact (K.defined_nhds _ _ hp).and
      (((K.hasDerivAt_pow_div hp).const_mul d).continuousAt.eventually (lt_mem_nhds hv))
  by_cases hpos : 0 < d
  · refine ⟨1, witness 1 (.inl one_pos) ?_⟩
    simpa only [Real.one_rpow, mul_one] using hpos
  obtain ⟨k, hk⟩ := h.resolve_left hpos
  have hn : n = ((2 * k + 1 : ℤ) : ℝ) := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by ring] at hk
    push_cast
    linarith
  refine ⟨-1, witness (-1) (hn ▸ RealPowerIsDefined.of_int_exponent (by norm_num) (2 * k + 1)) ?_⟩
  have he : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hn, Real.rpow_intCast, he.neg_one_zpow, mul_neg_one]
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hd)

private theorem cosIntegral_of_monomial_off_cut_leaves_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.conditions
      rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.body
      rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.offCutReal := by
  intro env hc _
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument, rubi04_01_12Rule026CosOfXPowerOverXClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, K.pow_neg_one,
    pow_defined_iff_real, realWithHeads_pow] at hc ⊢
  obtain ⟨t, ht⟩ := positive_monomial_argument hc.1 hc.2.2 E
  exact ⟨t, ⟨ht.mono fun _ h => h.1, ht.mono fun _ h => .inl h.1.ne_zero⟩,
    ht.mono fun _ h => h.1, ht.mono fun _ h => h.2⟩

theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument_holds_real :
    rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.HoldsForAllExponentsWithHeads
      rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by decide) Section08_04.cosIntegral_allHeadsHaveMeaning_real
    cosIntegral_of_monomial_off_cut_leaves_point fun E hE env hc t hF ho => by
      have K := PowerDerivativeLaws.realWithHeads E
      have ci := Section08_04.cosIntegral_derivativeLaws_real hE
      simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument, rubi04_01_12Rule026CosOfXPowerOverXClosedForm,
        ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        ci.head, ci.dom, FieldInterpretation.toInt?_eq, K.pow_neg_one] at hc hF ho ⊢
      have hD : ∀ᶠ v in 𝓝 t, env "d" * (PowerExtension.realWithHeads E).pow v (env "n") ∈ Set.Ioi (0 : ℝ) :=
        ho.2
      have hn := hc.2.1
      have hp := ho.1.self_of_nhds
      have ht0 := K.ne_zero _ _ hp
      obtain ⟨G', hG, hG'⟩ := ci.deriv _ hD.self_of_nhds
      refine ⟨⟨ho, .inl hn⟩, ?_⟩
      have hcomp := hasDerivAt_fun_comp (f := fun v => env "d" * (PowerExtension.realWithHeads E).pow v (env "n"))
        hG ((K.hasDerivAt_pow_div hp).const_mul (env "d"))
      refine (hcomp.mul_const (env "n")⁻¹).congr_deriv ?_
      change _ = FieldInterpretation.real.cos (env "d" * (PowerExtension.realWithHeads E).pow t (env "n")) * t⁻¹
      rw [← hG']
      have hd := hc.1
      have hpow := right_ne_zero_of_mul (show 0 < env "d" * (PowerExtension.realWithHeads E).pow t (env "n") from hD.self_of_nhds).ne'
      field_simp

/-- The result's real domain excludes exactly the nonpositive arguments of the written Ci head. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument_result_argument_positive
    (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real [Heads.cosIntegral]) (env : String → ℝ)
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument.result) :
    0 < env "d" * (env "x") ^ (env "n") := by
  have ci := Section08_04.cosIntegral_derivativeLaws_real hE
  simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument, rubi04_01_12Rule026CosOfXPowerOverXClosedForm,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ci.dom,
    FieldInterpretation.toInt?_eq, realWithHeads_pow] at h
  exact h.1.2

/-- Negative scale and odd order: the literal cosine integral has a real value at `x = −1`. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument_instance_real :
    let r := rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument
    let env : String → ℝ := fun s => if s = "d" ∨ s = "x" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body ∧
      ∀ e ∈ r.offCutReal, 0 < evalWithPowers FieldInterpretation.real PowerExtension.real env e := by
  norm_num [rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument, rubi04_01_12Rule026CosOfXPowerOverXClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, Real.rpow_neg_one, Real.rpow_one]
  exact ⟨1, by norm_num⟩


end OSR.Rubi
