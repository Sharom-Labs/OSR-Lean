module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Polynomial
public import OSR.Rubi.Chapter03.Section03_05.ProofsRule015LinearPowerTimesLogOfBinomialInExpReduction
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.RefutationsOfPoweredLogarithmsByParts -- shake: keep (export discovers the refutations here)
import OSR.Rubi.Chapter03.Section03_05.ProofsRule015LinearPowerTimesLogOfBinomialInExpReduction
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.LogarithmRatios

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: integration by parts with `ln (c (P/Q)^p)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A quotient of polynomials is differentiable where the denominator is not zero. -/
theorem Section03_05.differentiableAt_polynomial_quotient {f g : 𝕜 → 𝕜} {p q : Polynomial 𝕜} {t : 𝕜} (hp : ∀ v, f v = p.eval v)
    (hq : ∀ v, g v = q.eval v) (h0 : g t ≠ 0) : DifferentiableAt 𝕜 (fun v => f v * (g v)⁻¹) t := by
  obtain rfl : f = fun v => p.eval v := funext hp
  obtain rfl : g = fun v => q.eval v := funext hq
  exact (Polynomial.differentiableAt p).fun_mul ((Polynomial.differentiableAt q).fun_inv h0)

/-- The derivative of `ln (c u ^ p)`. -/
theorem Section03_05.hasDerivAt_ln_const_mul_pow (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) {u : 𝕜 → 𝕜} {c p u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h0 : u t ≠ 0) (hp : P.powDefined (u t) p) (hl : I.lnDefined (c * P.pow (u t) p)) :
    HasDerivAt (fun v => I.ln (c * P.pow (u v) p)) (p * (u' * (u t)⁻¹)) t :=
  hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul c (log_deriv_pow K
    (hu.congr_deriv (by rw [mul_comm u', mul_inv_cancel_left₀ h0])) hp)) hl

/-- Integration by parts with the factor `(a + b ln (c u ^ p)) ^ n`. -/
theorem Section03_05.deriv_parts_ln_power (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) {A u Φ : 𝕜 → 𝕜} {A' a b c n p t : 𝕜}
    (hA : HasDerivAt A A' t) (hu : DifferentiableAt 𝕜 u t) (hp : P.powDefined (u t) p)
    (hl : I.lnDefined (c * P.pow (u t) p)) (hn : P.powDefined (a + b * I.ln (c * P.pow (u t) p)) n)
    (hΦ : HasDerivAt Φ (A t * P.pow (a + b * I.ln (c * P.pow (u t) p)) (n + -1) * deriv u t * (u t)⁻¹) t) :
    HasDerivAt (fun v => A v * P.pow (a + b * I.ln (c * P.pow (u v) p)) n + -(b * n * p * Φ v))
      (A' * P.pow (a + b * I.ln (c * P.pow (u t) p)) n) t := by
  have u0 := K.ne_zero _ _ hp
  have l0 := K.ne_zero _ _ hn
  have Dp := hasDerivAt_pow_of_hasDerivAt K (((hasDerivAt_ln_const_mul_pow K L hu.hasDerivAt u0 hp hl).const_mul b).const_add a) hn
  have h1 : P.pow (a + b * I.ln (c * P.pow (u t) p)) (n + -1) =
      P.pow (a + b * I.ln (c * P.pow (u t) p)) n * (a + b * I.ln (c * P.pow (u t) p))⁻¹ := by
    rw [← sub_eq_add_neg, K.pow_sub_one _ l0, div_eq_mul_inv]
  refine ((hA.fun_mul Dp).fun_add (hΦ.const_mul (b * n * p)).fun_neg).congr_deriv ?_
  rw [h1]
  field_simp
  ring

/-- RUBI 3.5 #4, for both domains. -/
theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.conditions rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.result rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.1.1.2
  have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.2 w.1.2
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      tauto, ?_⟩⟩
  have h9 := Section03_05.deriv_parts_ln_power (u := fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) K L (hasDerivAt_id' t) key.self_of_nhds.2.2 w.1.1.2 w.1.2 w.2 hΦ
  exact h9.congr_deriv (one_mul _)

/-- RUBI 3.5 #6, for both domains. -/
theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.conditions rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.result rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨m1, ⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.2.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.2.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.2.1.1.1.1, w.2.1.1.1.2.1, q0 v w.2.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.2.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.2.1.1.1.1, w.2.1.1.1.2.1, q0 t w.2.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.2.1.1.2
  have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.2.1.1.2 w.2.1.2
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
  have shift' : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) (m + 1) := fun v h => by
    simpa using K.shift_defined _ _ 1 h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2.2
      have h3 := shift' v w.1
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := shift' v w.1
      tauto, ?_⟩⟩
  have h9 := Section03_05.deriv_parts_ln_power (u := fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) K L (Section03_05.hasDerivAt_linear_power_add_one K w.1) key.self_of_nhds.2.2 w.2.1.1.2 w.2.1.2 w.2.2 hΦ
  refine ((h9.mul_const (e * (m + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  field_simp

/-- RUBI 3.5 #35, for both domains. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.conditions rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.body rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.result rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.1.1.2
  have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.2 w.1.2
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · filter_upwards [hF, key] with v w z
    tauto
  refine ((h1.fun_mul Dl).fun_add (h2.const_mul n).fun_neg).congr_deriv ?_
  ring

/-- RUBI 3.5 #36, for both domains. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.conditions rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.body rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.result rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.integrals := by
  intro env _ t hF
  simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hF ⊢
  generalize env "c" = c, env "n" = n, env "Px0" = Px0, env "Px1" = Px1, env "Px2" = Px2, env "Qx0" = Qx0, env "Qx1" = Qx1, env "Qx2" = Qx2 at *
  have w := hF.self_of_nhds
  have u0 : ∀ v, P.powDefined (Px0 + Px1 * v + Px2 * v ^ 2) n → Px0 + Px1 * v + Px2 * v ^ 2 ≠ 0 := fun v h => K.ne_zero _ _ h
  have D : HasDerivAt (fun v => Px0 + Px1 * v + Px2 * v ^ 2) (Px1 + Px2 * (2 * t)) t :=
    ((((hasDerivAt_id' t).const_mul Px1).const_add Px0).fun_add ((hasDerivAt_pow 2 t).const_mul Px2)).congr_deriv
      (by push_cast; ring)
  have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L D (u0 t w.1.1) w.1.1 w.1.2
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · exact hF.mono fun v w => .inl (u0 v w.1.1)
  refine ((h1.fun_mul Dl).fun_add (h2.const_mul n).fun_neg).congr_deriv ?_
  ring
end

/-- RUBI 3.5 #4, over ℝ. -/
theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_real : rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #4, off the branch cut. -/
theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction_holds_complex : rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads, Heads.isPolynomial, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) hE
      have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
        (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) _ rfl [f] [])
      simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (hasNonzeroDerivativeNear_cpow_const p0 Du (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => reductionHoldsForAllExponents_append_conditions (rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) _ rfl [f] []))

/-- RUBI 3.5 #5, with `ln |·|` over ℝ. -/
theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm_holds_real : rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.heads, Heads.isPolynomial, Heads.derivative], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.heads]) hE
    have hpoly : ∀ f, (FieldInterpretation.real.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm.heads]) _ rfl [f] [])
    simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
    obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
    have q0 : ∀ v, (¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v] = 0 ∨ (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v]) (-1)) → ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
      fun v h => h.elim id (K.ne_zero _ _)
    have key : ∀ᶠ v in 𝓝 t, (¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "P" [v] = 0 ∧ ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
        (∀ᶠ v in 𝓝 v, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
          DifferentiableAt ℝ (fun v => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v])⁻¹)) v := by
      filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
      have h := K.ne_zero _ _ w.1.1.1.2
      exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
        Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
    have w := hF.self_of_nhds
    have hex : ∃ v, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
      ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
    have u0 := K.ne_zero _ _ w.1.1.1.2
    have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.1.2 w.1.1.2
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined v n → (PowerExtension.realWithHeads E).powDefined v (n + -1) := fun v h => by
      simpa using K.shift_defined _ _ (-1) h
    have y0 : ∀ v, (¬d + e * v = 0 ∨ (PowerExtension.realWithHeads E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
    refine ⟨by
        filter_upwards [hF, key] with v w z
        have h2 := shift _ w.1.2
        have h3 := y0 v w.2
        exact ⟨⟨⟨h3, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
        filter_upwards [hF, key] with v w z
        have h3 := y0 v w.2
        exact ⟨⟨h3, w.1⟩, .inl e0⟩, ?_⟩⟩
    have h9 := Section03_05.deriv_parts_ln_power (u := fun v => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Q" [v])⁻¹)) K L (hasDerivAt_fun_comp (f := fun v => d + e * v) (Real.hasDerivAt_log (y0 t w.2)) (((hasDerivAt_id' t).const_mul e).const_add d)) key.self_of_nhds.2.2 w.1.1.1.2 w.1.1.2 w.1.2 hΦ
    refine ((h9.mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
    field_simp⟩

/-- RUBI 3.5 #5, off the branch cuts. -/
theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction_holds_complex : rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads, Heads.isPolynomial, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads]) hE
      have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
        (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads]) _ rfl [f] [])
      simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (hasNonzeroDerivativeNear_cpow_const p0 Du (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2))) fun E hE env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have rd := (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
    have hpoly : ∀ f, (complexAwayFromLogCut E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction.heads]) _ rfl [f] [])
    replace hcs := fun c hc => hcs c (List.mem_append_left _ hc)
    simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionNonconstantFunction, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
    obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
    have q0 : ∀ v, (¬(complexAwayFromLogCut E).ext.fn "Q" [v] = 0 ∨ (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).ext.fn "Q" [v]) (-1)) → ¬(complexAwayFromLogCut E).ext.fn "Q" [v] = 0 :=
      fun v h => h.elim id (K.ne_zero _ _)
    have key : ∀ᶠ v in 𝓝 t, (¬(complexAwayFromLogCut E).ext.fn "P" [v] = 0 ∧ ¬(complexAwayFromLogCut E).ext.fn "Q" [v] = 0) ∧
        (∀ᶠ v in 𝓝 v, (complexAwayFromLogCut E).ext.fnDefined "P" [v] ∧ (complexAwayFromLogCut E).ext.fnDefined "Q" [v] ∧ ¬(complexAwayFromLogCut E).ext.fn "Q" [v] = 0) ∧
          DifferentiableAt ℂ (fun v => ((complexAwayFromLogCut E).ext.fn "P" [v] * ((complexAwayFromLogCut E).ext.fn "Q" [v])⁻¹)) v := by
      filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
      have h := K.ne_zero _ _ w.1.1.1.2
      exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
        Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
    have w := hF.self_of_nhds
    have hex : ∃ v, (complexAwayFromLogCut E).ext.fnDefined "P" [v] ∧ (complexAwayFromLogCut E).ext.fnDefined "Q" [v] ∧ ¬(complexAwayFromLogCut E).ext.fn "Q" [v] = 0 :=
      ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
    have u0 := K.ne_zero _ _ w.1.1.1.2
    have Dl := Section03_05.hasDerivAt_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.1.2 w.1.1.2
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined v n → (powerAwayFromLogCut E).powDefined v (n + -1) := fun v h => by
      simpa using K.shift_defined _ _ (-1) h
    have y0 : ∀ v, (¬d + e * v = 0 ∨ (powerAwayFromLogCut E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
    refine ⟨by
        filter_upwards [hF, key, hD] with v w z z'
        have h2 := shift _ w.1.2
        have h3 := y0 v w.2
        exact ⟨⟨⟨z'.2, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
        filter_upwards [hF, key, hD] with v w z z'
        have h3 := y0 v w.2
        exact ⟨⟨z'.2, w.1⟩, .inl e0⟩, ?_⟩⟩
    have h9 := Section03_05.deriv_parts_ln_power (u := fun v => ((complexAwayFromLogCut E).ext.fn "P" [v] * ((complexAwayFromLogCut E).ext.fn "Q" [v])⁻¹)) K L (hasDerivAt_fun_comp (f := fun v => d + e * v) (L.ln _ hD.self_of_nhds.2) (((hasDerivAt_id' t).const_mul e).const_add d)) key.self_of_nhds.2.2 w.1.1.1.2 w.1.1.2 w.1.2 hΦ
    refine ((h9.mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
    field_simp

/-- RUBI 3.5 #6, over ℝ. -/
theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_real : rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #6, off the branch cut. -/
theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction_holds_complex : rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads, Heads.isPolynomial, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) hE
      have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
        (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) _ rfl [f] [])
      simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨-, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.2.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (hasNonzeroDerivativeNear_cpow_const p0 Du (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => reductionHoldsForAllExponents_append_conditions (rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionNonconstantFunction.heads]) _ rfl [f] []))

/-- RUBI 3.5 #35, over ℝ. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_holds_real : rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #35, off the branch cut. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction_holds_complex : rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads, Heads.isPolynomial, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads]) hE
      have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
        (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads]) _ rfl [f] [])
      simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (hasNonzeroDerivativeNear_cpow_const p0 Du (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsNonconstantFunction.heads]) _ rfl [f] []))
      fun _ hc _ _ c hm => hc c (List.mem_append_left _ hm)

/-- RUBI 3.5 #36, over ℝ. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_real : rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.HoldsForAllExponentsWithHeads rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads], fun E _ => rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- RUBI 3.5 #36, off the branch cut. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction_holds_complex : rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      generalize env "Px0" = a, env "Px1" = b, env "Px2" = c, env "n" = n, env "c" = k at *
      have hd : ∀ v : ℂ, HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * v) v := fun v =>
        ((((hasDerivAt_id' v).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
          (by push_cast; ring)
      have hv : HasNonzeroDerivativeNear t fun v => a + b * v + c * v ^ 2 := ⟨fun v => b + 2 * c * v,
        (eventually_linear_ne_zero (b := 2 * c) (hcs.2.imp id fun h => mul_ne_zero two_ne_zero h)).mono fun v h => ⟨hd v, h⟩⟩
      refine ⟨hF.mono fun v w => w.1.1, ?_⟩
      exact (hasNonzeroDerivativeNear_cpow_const hcs.1 (.of_forall fun v => (hd v).differentiableAt) hv (hF.mono fun v w => .inr w.1.1)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF.self_of_nhds.1.2)))
    fun E _ => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E))
      fun env _ t _ c hc => by simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts] at hc

end OSR.Rubi
