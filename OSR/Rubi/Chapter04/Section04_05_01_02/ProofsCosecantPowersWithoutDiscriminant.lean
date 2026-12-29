module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: reciprocal cosecant power without the discriminant selector

The sign/order guard is used to separate the scalar from the cosecant.
The affine power then crosses the sine denominator at integer order.
None of these steps compares the squares of the affine coefficients.

The separate sign/order guard cannot be dropped outright: with negative
sine and negative `d`, the source scaled cosecant may admit a half power
while the written unscaled sine does not. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.5.1.2 #84 with a positive `d` or an integer exponent `n`. -/
def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector : CalculusRule := {rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting with
  id := "integration.rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:84"
  conditions := [.int (.var "m"), .or (.int (.var "n")) (.gt (.var "d") (.int 0))]}

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_holds_of_laws (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) (V : InverseAndHalfIntegerPowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.conditions rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.body
        rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.result rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.or (.int (.var "n")) (.gt (.var "d") (.int 0))) (by
      simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector]))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "m")) (by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting]))
  simp only [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hm hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨⟨hs, h1⟩, -, h2⟩ := hF
  have hs0 := L.fn.csc_ne _ hs
  have inv : ∀ w, P.powDefined (d * I.fn .csc w) n → P.powDefined (I.sin w) n ∧
      P.pow (I.sin w) n * P.pow (d * I.fn .csc w) n = P.pow d n := by
    intro w hw
    obtain ⟨h3, h4⟩ := U.mul_pow_of_int_or_pos L.alg hb hw
    obtain ⟨h5, h6⟩ := V.inv _ _ h3
    rw [L.fn.csc_eq, inv_inv] at h5 h6
    have h8 := L.alg.mul_int _ _ (-1) h5
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg] at h8
    refine ⟨h8.1, ?_⟩
    rw [h4, h8.2, h6, L.fn.csc_eq]
    have := L.alg.ne_zero _ _ (L.fn.csc_eq w ▸ h3)
    rw [zpow_neg_one, mul_left_comm, inv_mul_cancel₀ this, mul_one]
  obtain ⟨h3, h4⟩ := inv _ h1
  have h5 := L.alg.ne_zero _ _ h3
  have h6 := L.pow.ne_zero _ _ h2
  have h7 : a + b * I.fn .csc (e + f * x) =
      (b + a * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    rw [L.fn.csc_eq]; field_simp; ring
  have h8 : b + a * I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (h7 ▸ h6)
  have h9 := L.pow.pow_eq_pow_mul_zpow k hs0 (q := k + n) (add_comm _ _)
  have h10 := zpow_ne_zero k hs0
  refine ⟨⟨h3, hs, h1⟩, ⟨L.pow.int_defined _ k h8, L.pow.defined_of_eq_add_int k h3 (add_comm _ _),
    by rw [h9]; exact mul_ne_zero h5 h10⟩, ?_, ?_⟩
  · rw [h7, h9, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
    field_simp
  · have hd : ContinuousAt (fun w => d * I.fn .csc (e + f * w)) x := by
      have h := ((L.fn.sin _).comp x (hasStrictDerivAt_affine e f x).hasDerivAt).continuousAt
      simp only [L.fn.csc_eq]
      exact continuousAt_const.mul (h.inv₀ hs0)
    refine (hasDerivAt_const x (P.pow d n)).congr_of_eventuallyEq ?_
    filter_upwards [hd.eventually (L.pow.defined_nhds _ _ h1)] with w hw
    exact (inv _ hw).2

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_holds_real : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_holds_of_laws InterpretationLaws.real PowerDefinedOfPositiveScaleLaw.real (InverseAndHalfIntegerPowerLaws.real .none)

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_holds_complex : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_holds_of_laws InterpretationLaws.complex PowerDefinedOfPositiveScaleLaw.complex (InverseAndHalfIntegerPowerLaws.complex .none)

/-- The determinant may vanish: here `a = b = 1` and `m = n = 1`. -/
noncomputable def reciprocalCosecantWithoutDiscriminantSample (v : String) : ℝ :=
  if v = "e" then Real.pi / 2 else 1

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector_instance :
    let r := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real
      reciprocalCosecantWithoutDiscriminantSample c) ∧
    DefinedWithPowers .real PowerExtension.real
      (Function.update reciprocalCosecantWithoutDiscriminantSample "x" 0) r.body := by
  norm_num [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingWithoutDiscriminantSelector, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, reciprocalCosecantWithoutDiscriminantSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, RealFunctions.csc, Toolkit.intValue_real_one]

end OSR.Rubi
