module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Rubi.Chapter02.Section02_03.StatedVersion4_16Rules001To061WithExp
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: rules with a closed form, and reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivative of `(c + d x)^p F^(a + b (c + d x)^n)`. -/
theorem Section02_03.hasDerivAt_linear_power_mul_exponential (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    {F a b c d n p t : 𝕜} (hp : P.powDefined (c + d * t) p) (hn : P.powDefined (c + d * t) n)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * v) n)) :
    HasDerivAt (fun v => P.pow (c + d * v) p * P.pow F (a + b * P.pow (c + d * v) n))
      (d * P.pow (c + d * t) p / (c + d * t) * P.pow F (a + b * P.pow (c + d * t) n) *
        (p + b * n * I.ln F * P.pow (c + d * t) n)) t :=
  ((hasDerivAt_linear_pow_div K hp).fun_mul
    (B.hasDerivAt_pow_comp C (((hasDerivAt_linear_pow_div K hn).const_mul b).const_add a) h)).congr_deriv (by ring)

/-- RUBI 2.3 #13 -/
theorem rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm.conditions rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm.body rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨rfl, hde, hb, hf, hn, h1⟩ := hcs
  have hE := hF.mono fun _ h => h.1
  have hC := hF.mono fun _ h => h.2.1
  have hU := hF.mono fun _ h => h.2.2
  have hC0 := hC.self_of_nhds
  have hu := K.ne_zero _ _ hC0
  have hz := K.ne_zero _ _ hE.self_of_nhds
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hf] using hde
    simp [this] at hu
  have hX := B.monomial K A hb hd hn hC0 hU
  have hL := B.ln_ne _ hX.1 h1
  have hE' := hE.mono fun v h => K.defined_add_one h
  simp only [neg_add_cancel_right] at hE'
  have hN := A.ne_zero _ _ hC0
  refine ⟨?_, ?_⟩
  · filter_upwards [hE', hC, hU] with v h1 h2 h3
    have h4 := A.ne_zero _ _ h2
    have := hX.1
    simp [*]
  · have d1 := hasDerivAt_linear_pow_div K hC0
    have dE := IsExponentialBase.hasDerivAt_pow C hX ((d1.const_mul b).const_add a)
    have dN := ((((d1.const_mul (b * f * n))).mul_const (I.ln F)).fun_inv (by simp [hb, hf, hn, hL, hN]))
    refine (((K.hasDerivAt_affine_pow_div hE'.self_of_nhds).fun_mul dE).fun_mul dN).congr_deriv ?_
    rw [K.pow_add_neg_one n hz]
    have hef : e + f * t = f / d * (c + d * t) := by
      field_simp
      linear_combination hde
    generalize P.pow (e + f * t) n = V
    generalize P.pow F _ = W
    generalize P.pow (c + d * t) n = Y at *
    rw [hef] at hz ⊢
    generalize c + d * t = z at *
    field_simp
    ring

/-- RUBI 2.3 #1 -/
theorem rubi02_03Version4_16Rule001ExpPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Version4_16Rule001ExpPowerClosedForm.conditions rubi02_03Version4_16Rule001ExpPowerClosedForm.body rubi02_03Version4_16Rule001ExpPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi02_03Version4_16Rule001ExpPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hc, hb, hn, h1⟩ := hcs
  have hl : HasDerivAt (fun v => c * (a + b * v)) (c * b) t :=
    (hasStrictDerivAt_affine a b t).hasDerivAt.const_mul c
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero hl (by simp [hb, hc]) (hF.mono fun _ h => h.1)
  have hL := B.ln_ne _ hX.1 h1
  have h0 : b * c * n * I.ln F ≠ 0 := by simp [hb, hc, hn, hL]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := hX.1
    simp [*]
  have hE := IsExponentialBase.hasDerivAt_pow C hX hl
  refine ((hasDerivAt_pow_of_hasDerivAt K hE hF.self_of_nhds.2).mul_const _).congr_deriv ?_
  have h2 := IsExponentialBase.pow_ne_zero C hX (c * (a + b * t))
  field_simp

open OSR.Toolkit in
/-- RUBI 2.3 #98, release 4.17.3 -/
theorem rubi02_03Rule098ExpOfLinearPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule098ExpOfLinearPowerClosedForm.conditions rubi02_03Rule098ExpOfLinearPowerClosedForm.body rubi02_03Rule098ExpOfLinearPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi02_03Rule098ExpOfLinearPowerClosedForm, exponentialOfDTimesPowerMOfCTimesLinearPowerN, Toolkit.productExpression, nestedExponentialDerivativeDenominator,
    variableExpression, linearAPlusBTimesX, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = variableA, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = variableN at *
  obtain ⟨hmn, hd, hc, hb, hn, hm, h1⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.1
  have hN := A.ne_zero _ _ h0.1.1
  have hW := A.ne_zero _ _ h0.1.2
  have d1 := hasDerivAt_pow_of_hasDerivAt K ((hasDerivAt_linear_pow_div K h0.1.1).const_mul c) h0.1.2
  have d2 : HasDerivAt (fun v => P.pow (c * P.pow (variableA + b * v) variableN) m)
      (b * P.pow (c * P.pow (variableA + b * t) variableN) m / (variableA + b * t)) t := d1.congr_deriv (by
    field_simp
    linear_combination hmn)
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero (d2.const_mul d) (by simp [hd, hb, hW, hu])
    (hF.mono fun _ h => h.2)
  have hL := B.ln_ne _ hX.1 h1
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := A.ne_zero _ _ h.1.2
    have := hX.1
    simp [*]
  · have hl := (hasStrictDerivAt_affine variableA b t).hasDerivAt
    refine ((hl.fun_mul (IsExponentialBase.hasDerivAt_pow C hX (d2.const_mul d))).fun_mul
      (((d2.const_mul (b * d)).mul_const (I.ln F)).fun_inv (by simp [hb, hd, hL, hW]))).congr_deriv ?_
    generalize P.pow F _ = V
    generalize P.pow (c * P.pow (variableA + b * t) variableN) m = W at *
    generalize variableA + b * t = z at *
    field_simp
    ring

/-- RUBI 2.3 #16 and #17 -/
theorem rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.conditions rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.body rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.result rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨hb, hd, hn, h1⟩ := hcs
  have h0 := hF.self_of_nhds
  have hX := B.monomial K A hb hd hn h0.2.1 (hF.mono fun _ h => h.2.2)
  have hL := B.ln_ne _ hX.1 h1
  have key : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) n →
      P.powDefined (c + d * v) (m + -n) ∧ P.powDefined (c + d * v) (m + -n + 1) ∧
        P.pow (c + d * v) (m + -n) * P.pow (c + d * v) n = P.pow (c + d * v) m := fun v h2 h3 => by
    obtain ⟨h4, h5⟩ := A.pow_eq_pow_mul_pow_mul_zpow K 1 (-1) 0 (m + -n) h2 h3 (by push_cast; ring)
    refine ⟨h4, K.defined_add_one h4, ?_⟩
    have := A.ne_zero _ _ h3
    rw [h5]
    field_simp
  refine ⟨hF.mono fun v h => ⟨(key v h.1 h.2.1).1, h.2⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
  · have := (key v h.1 h.2.1).2.1
    have := hX.1
    simp [*]
  · obtain ⟨h4, h5, h6⟩ := key t h0.1 h0.2.1
    refine (((Section02_03.hasDerivAt_linear_power_mul_exponential K C B h5 h0.2.1 (hF.mono fun _ h => h.2.2)).mul_const _).fun_add
      (hΦ.const_mul _)).congr_deriv ?_
    have hu := K.ne_zero _ _ h4
    rw [K.pow_add_one _ hu, ← h6]
    field_simp
    ring

/-- RUBI 2.3 #18 and #19 -/
theorem rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.conditions rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.body rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.result rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨hd, hm, hL⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  refine ⟨hF.mono fun v h => ⟨(A.add _ _ _ h.1 h.2.1).1, h.2⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
  · have := K.defined_add_one h.1
    simp [*]
  · refine ((((Section02_03.hasDerivAt_linear_power_mul_exponential K C B (K.defined_add_one h0.1) h0.2.1 (hF.mono fun _ h =>
      h.2.2)).mul_const (d * (m + 1))⁻¹).fun_add
        (hΦ.const_mul (-(b * n * I.ln F * (m + 1)⁻¹)))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun v => by ring)
    have hu := K.ne_zero _ _ h0.1
    rw [K.pow_add_one _ hu, (A.add _ _ _ h0.1 h0.2.1).2]
    field_simp
    ring

/-- The derivative of `e X(x) E(x) ln(d x)^(n + 1)/(n + 1)`, with `x X' = μ X` and `E' = l E`. -/
theorem Section02_03.hasDerivAt_mul_exponential_mul_ln_power (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {X E : 𝕜 → 𝕜}
    {Y d e f g h l μ n t : 𝕜} (hX : HasDerivAt X (μ * Y) t) (hY : X t = t * Y)
    (hE : HasDerivAt E (E t * l) t) (hL : HasDifferentiableLogarithmAt I P (d * t)) (hn : P.powDefined (I.ln (d * t)) n)
    (h0 : n + 1 ≠ 0) (h1 : e * μ = f * h * (n + 1)) (h2 : g * h * (n + 1) = e * l) :
    HasDerivAt (fun v => e * X v * E v * P.pow (I.ln (d * v)) (n + 1) * (n + 1)⁻¹)
      (Y * E t * P.pow (I.ln (d * t)) n * (e + h * (f + g * t) * I.ln (d * t))) t := by
  have hz := hL.ne_zero C
  have hu := K.ne_zero _ _ hn
  have hl := hasDerivAt_pow_of_hasDerivAt K (HasDifferentiableLogarithmAt.comp ((hasStrictDerivAt_id t).const_mul d) hL).hasDerivAt
    (K.defined_add_one hn)
  refine ((((hX.const_mul e).fun_mul hE).fun_mul hl).mul_const _).congr_deriv ?_
  simp only [id]
  rw [K.pow_add_one _ hu, hY]
  have ht : t ≠ 0 := right_ne_zero_of_mul hz
  have hd : d ≠ 0 := left_ne_zero_of_mul hz
  clear hl hL hE hX
  generalize P.pow (I.ln (d * t)) n = V
  generalize I.ln (d * t) = L at *
  generalize E t = W
  field_simp
  linear_combination Y * W * V * L * h1 - Y * W * V * L * t * h2

variable {F' : Expr}

/-- RUBI 2.3 #6 -/
theorem rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (O : IsRestrictionOffBranchCuts I P rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.conditions F' rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.hasDerivAt_pow_comp C (F := F) (((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)) (hF.mono fun _ h => h.1.1.1)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (Section02_03.hasDerivAt_mul_exponential_mul_ln_power (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => v) (μ := 1) (Y := 1) ((hasDerivAt_id' t).congr_deriv (by simp)) (by simp)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #7 -/
theorem rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (O : IsRestrictionOffBranchCuts I P rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.conditions F' rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.hasDerivAt_pow_comp C (F := F) (((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)) (hF.mono fun _ h => h.1.1.1.2)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.1.1
    have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (Section02_03.hasDerivAt_mul_exponential_mul_ln_power (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => P.pow v (m + 1)) (μ := m + 1) (Y := P.pow t m) ((hasDerivAt_pow_of_hasDerivAt K (hasDerivAt_id' t) (K.defined_add_one h0.1.1.1.1)).congr_deriv (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; have := K.ne_zero _ _ h0.1.1.1.1; field_simp)) (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; ring)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #7, release 4.17.3 -/
theorem rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (O : IsRestrictionOffBranchCuts I P rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.conditions F' rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn, -⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.hasDerivAt_pow_comp C (F := F) (((hasDerivAt_id' t).const_mul v1).const_add v0) (hF.mono fun _ h => h.1.1.1)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (Section02_03.hasDerivAt_mul_exponential_mul_ln_power (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => v) (μ := 1) (Y := 1) ((hasDerivAt_id' t).congr_deriv (by simp)) (by simp)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #8, release 4.17.3 -/
theorem rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (O : IsRestrictionOffBranchCuts I P rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.conditions F' rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn, -⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.hasDerivAt_pow_comp C (F := F) (((hasDerivAt_id' t).const_mul v1).const_add v0) (hF.mono fun _ h => h.1.1.1.2)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.1.1
    have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (Section02_03.hasDerivAt_mul_exponential_mul_ln_power (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => P.pow v (m + 1)) (μ := m + 1) (Y := P.pow t m) ((hasDerivAt_pow_of_hasDerivAt K (hasDerivAt_id' t) (K.defined_add_one h0.1.1.1.1)).congr_deriv (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; have := K.ne_zero _ _ h0.1.1.1.1; field_simp)) (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; ring)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

theorem rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real : rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ExponentialBaseLaws.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex : rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E) (.complex E _ _)⟩⟩

theorem rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real : rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ExponentialBaseLaws.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex : rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E) (.complex E _ _)⟩⟩

theorem rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real : rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ExponentialBaseLaws.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex : rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E) (.complex E _ _)⟩⟩

theorem rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_real : rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ExponentialBaseLaws.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex : rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.HoldsForAllExponentsWithHeads rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide),
    rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E) (.complex E _ _)⟩⟩

/-! ### The theorems over ℝ and ℂ -/

theorem rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real : rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm.HoldsForAllExponents .real :=
  rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_complex : rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Version4_16Rule001ExpPowerClosedForm_holds_real : rubi02_03Version4_16Rule001ExpPowerClosedForm.HoldsForAllExponents .real :=
  rubi02_03Version4_16Rule001ExpPowerClosedForm_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Version4_16Rule001ExpPowerClosedForm_holds_complex : rubi02_03Version4_16Rule001ExpPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi02_03Version4_16Rule001ExpPowerClosedForm_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule098ExpOfLinearPowerClosedForm_holds_real : rubi02_03Rule098ExpOfLinearPowerClosedForm.HoldsForAllExponents .real :=
  rubi02_03Rule098ExpOfLinearPowerClosedForm_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule098ExpOfLinearPowerClosedForm_holds_complex : rubi02_03Rule098ExpOfLinearPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["d"] (by decide) <|
  rubi02_03Rule098ExpOfLinearPowerClosedForm_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponentsWithHeads rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.heads], fun E _ => rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)⟩

theorem rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponentsWithHeads rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.heads], fun E _ => rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (PowerAlgebraLaws.complex_with_heads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)⟩

theorem rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponentsWithHeads rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.heads], fun E _ => rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real E)⟩

theorem rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponentsWithHeads rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.heads], fun E _ => rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (PowerAlgebraLaws.complex_with_heads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)⟩

/-! ### Proofs written by a script -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 2.3, `rubi02_03Rule001ExpPowerClosedForm` -/
theorem rubi02_03Rule001ExpPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule001ExpPowerClosedForm.conditions rubi02_03Rule001ExpPowerClosedForm.body rubi02_03Rule001ExpPowerClosedForm.result rubi02_03Rule001ExpPowerClosedForm.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule001ExpPowerClosedForm) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule001ExpPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := P.pow F (v0 + v1 * x)) (e := n + -1) (r := P.pow (P.pow F (v0 + v1 * x)) n * (P.pow F (v0 + v1 * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F v0 v1 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl H1)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H3))
  have hn2 : n * I.ln F * v1 ≠ 0 := by
    rw [show n * I.ln F * v1 = I.ln F * n * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H1)
  refine ⟨⟨⟨⟨H4, H5⟩, hb1, hn2⟩, fun h => absurd h (by decide), ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln F = X3 at *
  field_simp

theorem rubi02_03Rule001ExpPowerClosedForm_holds_real : rubi02_03Rule001ExpPowerClosedForm.HoldsForAllExponents .real :=
  (rubi02_03Rule001ExpPowerClosedForm_holds_of_laws InterpretationLaws.real (.real .none)).antiderivative_holds_of_no_integrals

theorem rubi02_03Rule001ExpPowerClosedForm_holds_complex : rubi02_03Rule001ExpPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  (rubi02_03Rule001ExpPowerClosedForm_holds_of_laws InterpretationLaws.complex (.complex .none)).antiderivative_holds_of_no_integrals


/-- RUBI 2.3, `rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm` -/
theorem rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.conditions rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.body rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.result rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨⟨H1, hq1⟩, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e * g ≠ 0 := by
    rw [show e * g = e * g by ring]
    exact mul_ne_zero (H3) (H5)
  obtain rfl : m = (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) + 1) (r := P.pow (d + e * x) ((-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g)) * (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) + 1 + -1) (r := P.pow (d + e * x) ((-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g))) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F v0 v1 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl H2)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H6))
  have hn3 : v1 * e * I.ln F ≠ 0 := by
    rw [show v1 * e * I.ln F = e * I.ln F * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn2)) (H2)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, hb1, hn3⟩, fun h => absurd h (by decide), ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.ln F = X1 at *
  generalize P.pow F (v0 + v1 * x) = X2 at *
  generalize P.pow (d + e * x) ((-(d * g * X1 * v1) + e * f * X1 * v1 - e * g) / (e * g)) = X3 at *
  field_simp
  ring

theorem rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm_holds_real : rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.HoldsForAllExponents .real :=
  (rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm_holds_of_laws InterpretationLaws.real (.real .none)).antiderivative_holds_of_no_integrals

theorem rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm_holds_complex : rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  (rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm_holds_of_laws InterpretationLaws.complex (.complex .none)).antiderivative_holds_of_no_integrals


/-- RUBI 2.3, `rubi02_03Rule009ExpClosedForm` -/
theorem rubi02_03Rule009ExpClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule009ExpClosedForm.conditions rubi02_03Rule009ExpClosedForm.body rubi02_03Rule009ExpClosedForm.result rubi02_03Rule009ExpClosedForm.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule009ExpClosedForm) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule009ExpClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one,
    Int.cast_zero,
    IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H1) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c) (b * d) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H3))
  have hn3 : b * d * I.ln F ≠ 0 := by
    rw [show b * d * I.ln F = b * d * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn2)
  refine ⟨⟨⟨hF, hb1, hn3⟩, fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow F (a + b * (c + d * x)) = X1 at *
  generalize I.ln F = X2 at *
  field_simp

theorem rubi02_03Rule009ExpClosedForm_holds_real : rubi02_03Rule009ExpClosedForm.HoldsForAllExponents .real :=
  (rubi02_03Rule009ExpClosedForm_holds_of_laws InterpretationLaws.real (.real .none)).antiderivative_holds_of_no_integrals

theorem rubi02_03Rule009ExpClosedForm_holds_complex : rubi02_03Rule009ExpClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  (rubi02_03Rule009ExpClosedForm_holds_of_laws InterpretationLaws.complex (.complex .none)).antiderivative_holds_of_no_integrals


/-- RUBI 2.3, `rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm` -/
theorem rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.conditions rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.body rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.result rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨H1, H2, H3, ⟨H4, hq1⟩, H5, H6, H7⟩ := hc
  have hn1 : u1 * w1 ≠ 0 := by
    rw [show u1 * w1 = u1 * w1 by ring]
    exact mul_ne_zero (H1) (H3)
  obtain rfl : m = (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x) (e := (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) + 1) (r := P.pow (u0 + u1 * x) ((-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1)) * (u0 + u1 * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := u0 + u1 * x) (e := (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) + 1 + -1) (r := P.pow (u0 + u1 * x) ((-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1))) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : c * v1 ≠ 0 := by
    rw [show c * v1 = c * v1 by ring]
    exact mul_ne_zero (H6) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * v0) (c * v1) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn2)
  have hn3 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H7))
  have hn4 : v1 * c * u1 * I.ln F ≠ 0 := by
    rw [show v1 * c * u1 * I.ln F = c * I.ln F * u1 * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (hn3)) (H1)) (H2)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, hb1, hn4⟩, fun h => absurd h (by decide), ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.ln F = X1 at *
  generalize P.pow F (c * (v0 + v1 * x)) = X2 at *
  generalize P.pow (u0 + u1 * x) ((-(c * X1 * u0 * v1 * w1) + c * X1 * u1 * v1 * w0 - u1 * w1) / (u1 * w1)) = X3 at *
  field_simp
  ring

theorem rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm_holds_real : rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.HoldsForAllExponents .real :=
  (rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm_holds_of_laws InterpretationLaws.real (.real .none)).antiderivative_holds_of_no_integrals

theorem rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm_holds_complex : rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  (rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm_holds_of_laws InterpretationLaws.complex (.complex .none)).antiderivative_holds_of_no_integrals


/-- RUBI 2.3, `rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm` -/
theorem rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.conditions rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.body rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.result rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨⟨hF, hb1, hn2⟩, fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X1 at *
  generalize I.ln F = X2 at *
  field_simp

theorem rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm_holds_real : rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.HoldsForAllExponents .real :=
  (rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm_holds_of_laws InterpretationLaws.real (.real .none)).antiderivative_holds_of_no_integrals

theorem rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm_holds_complex : rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  (rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm_holds_of_laws InterpretationLaws.complex (.complex .none)).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
