module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `(i x)^r (h (e + f ln(g x^m)))^q sinh(d (a + b ln(c x^n)))` as two integrals

`(i x)^r (c x^n)^(±b d) / x^(r ± b d n)` has the derivative 0.  Over ℂ the branch cuts of `c x^n` and `x` are left out.
Over ℝ the powers of `x` in the result are replaced by powers of `|x|`, and the formula holds for both signs of `x`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `g` is `x^(r + k n)` or `|x|^(r + k n)`. -/
theorem Section06_07_08.hasDerivAt_product_of_monomial_powers_ratio_zero [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {i c r n k t G' : 𝕜} {g : 𝕜 → 𝕜}
    (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n) (h3 : P.powDefined (c * P.pow t n) k)
    (hg : HasDerivAt g G' t) (hG : G' = (r + k * n) * g t / t) (h0 : g t ≠ 0) :
    HasDerivAt (fun v => P.pow (i * v) r * P.pow (c * P.pow v n) k * ((g v)⁻¹ * 2⁻¹)) 0 t := by
  subst hG
  have t0 := K.ne_zero _ _ h2
  have i0 := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  have c0 := left_ne_zero_of_mul (K.ne_zero _ _ h3)
  have p0 := A.ne_zero _ _ h2
  refine (((K.hasDerivAt_const_mul_pow_div h1).fun_mul (K.hasDerivAt_comp_div h3 ((K.hasDerivAt_pow_div h2).const_mul c))).fun_mul
    ((hg.fun_inv h0).mul_const _)).congr_deriv ?_
  field_simp
  ring

theorem Section06_07_08.hasDerivAt_abs_rpow {E : HeadInterpretation ℝ} {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    HasDerivAt (fun v => (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) s)
      (s * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) s / t) t := by
  have h1 : HasDerivAt (fun v : ℝ => |v|) (|t| / t) t := by
    refine (hasDerivAt_abs ht).congr_deriv ?_
    rcases ht.lt_or_gt with h | h
    · rw [abs_of_neg h, sign_neg h]
      simp [neg_div, div_self ht]
    · rw [abs_of_pos h, sign_pos h]
      simp [div_self ht]
  have h2 := (PowerDerivativeLaws.realWithHeads E).hasDerivAt_comp_div (.inl (abs_pos.2 ht) : (PowerExtension.realWithHeads E).powDefined |t| s) h1
  refine h2.congr_deriv ?_
  have := abs_ne_zero.2 ht
  change _ = s * (PowerExtension.realWithHeads E).pow |t| s / t
  field_simp

/-- `g₁` and `g₂` are `x^(r ∓ b d n)` or `|x|^(r ∓ b d n)`. -/
theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {a b c d i r n t W : 𝕜}
    {g₁ g₂ Φ₁ Φ₂ : 𝕜 → 𝕜} {G₁ G₂ : 𝕜} (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n)
    (h3 : ∀ k, P.powDefined (c * P.pow t n) k ∧ P.pow (c * P.pow t n) k = I.exp (k * I.ln (c * P.pow t n)))
    (hg₁ : HasDerivAt g₁ G₁ t) (hG₁ : G₁ = (r + -(b * d * n)) * g₁ t / t) (h₁ : g₁ t ≠ 0)
    (hg₂ : HasDerivAt g₂ G₂ t) (hG₂ : G₂ = (r + b * d * n) * g₂ t / t) (h₂ : g₂ t ≠ 0)
    (H1 : HasDerivAt Φ₁ (g₁ t * W) t) (H2 : HasDerivAt Φ₂ (g₂ t * W) t) :
    HasDerivAt (fun v => -(I.exp (-(a * d)) * P.pow (i * v) r * P.pow (c * P.pow v n) (-(b * d)) *
        ((g₁ v)⁻¹ * 2⁻¹) * Φ₁ v) + I.exp (a * d) * P.pow (i * v) r * P.pow (c * P.pow v n) (b * d) *
        ((g₂ v)⁻¹ * 2⁻¹) * Φ₂ v)
      (P.pow (i * t) r * W * I.fn .sinh (d * (a + b * I.ln (c * P.pow t n)))) t := by
  have k1 := Section06_07_08.hasDerivAt_product_of_monomial_powers_ratio_zero K A h1 h2 (h3 (-(b * d))).1 hg₁ (by rw [hG₁]; ring) h₁
  have k2 := Section06_07_08.hasDerivAt_product_of_monomial_powers_ratio_zero K A h1 h2 (h3 (b * d)).1 hg₂ hG₂ h₂
  have e1 : d * (a + b * I.ln (c * P.pow t n)) = a * d + b * d * I.ln (c * P.pow t n) := by ring
  have e2 : -(b * d) * I.ln (c * P.pow t n) = -(b * d * I.ln (c * P.pow t n)) := by ring
  refine ((((k1.const_mul (I.exp (-(a * d)))).fun_mul H1).fun_neg.fun_add
    ((k2.const_mul (I.exp (a * d))).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [fc.sinh_exp, e1, (h3 _).2, (h3 _).2, e2, fc.exp_add, fc.exp_neg, fc.exp_neg]
    have hX := fc.exp_ne (a * d)
    have hY := fc.exp_ne (b * d * I.ln (c * P.pow t n))
    generalize I.exp (a * d) = X at *
    generalize I.exp (b * d * I.ln (c * P.pow t n)) = Y at *
    field_simp
    ring
  · dsimp only
    ring

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.conditions rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.body rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1.1, this.2.1.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- `F'` is the integrand, where the powers of `x` and of `c x^n` have a value. -/
theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.body ∧ (∀ k, P.powDefined v k) ∧
        ∀ k, P.powDefined (env "c" * P.pow v (env "n")) k ∧ P.pow (env "c" * P.pow v (env "n")) k =
          I.exp (k * I.ln (env "c" * P.pow v (env "n")))) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.conditions F' rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.result rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF'
  simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined v k := fun k => hG.mono fun v h => h.1 k
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined (env "c" * P.pow v (env "n")) k := fun k => hG.mono fun v h => (h.2 k).1
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬P.pow v k = 0 := fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives K A fc hF.1.1.self_of_nhds (hp _).self_of_nhds hG.self_of_nhds.2
    (K.hasDerivAt_pow_div (hp _).self_of_nhds) rfl (h0 _).self_of_nhds
    (K.hasDerivAt_pow_div (hp _).self_of_nhds) rfl (h0 _).self_of_nhds H1 H2

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.heads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.heads], fun E _ => ⟨rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, fun k => .inl h2.2.2, fun k => ⟨.inl h2.1.2,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2.1.2) k).trans (by rw [mul_comm]; rfl)⟩⟩

/-- Powers of `|x|` in place of powers of `x` in the result and in the new integrals: they have a value for both signs
of `x`. -/
def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm : CalculusRule := {rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion with
  id := rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.id ++ "AbsoluteValueForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  offCutComplex := []}

noncomputable def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads], fun E _ env _ t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionAbsoluteValueForm, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, abs_defined_real] at hF ⊢
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.2.1.1.mono fun v h => K.ne_zero _ _ h
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) k :=
    fun k => hx.mono fun v h => .inl (abs_pos.2 h)
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬(PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) k = 0 :=
    fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined
      (env "c" * (PowerExtension.realWithHeads E).pow v (env "n")) k := fun k => hF.2.1.2.mono fun v h => .inl h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives K A fc hF.1.1.self_of_nhds hF.2.1.1.self_of_nhds
    (fun k => ⟨(hu k).self_of_nhds,
      (Real.rpow_def_of_pos hF.2.1.2.self_of_nhds k).trans (by rw [mul_comm]; rfl)⟩)
    (Section06_07_08.hasDerivAt_abs_rpow hx.self_of_nhds _) rfl (h0 _).self_of_nhds
    (Section06_07_08.hasDerivAt_abs_rpow hx.self_of_nhds _) rfl (h0 _).self_of_nhds H1 H2

/-- `g₁` and `g₂` are `x^(r ∓ b d n)` or `|x|^(r ∓ b d n)`. -/
theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {a b c d i r n t W : 𝕜}
    {g₁ g₂ Φ₁ Φ₂ : 𝕜 → 𝕜} {G₁ G₂ : 𝕜} (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n)
    (h3 : ∀ k, P.powDefined (c * P.pow t n) k ∧ P.pow (c * P.pow t n) k = I.exp (k * I.ln (c * P.pow t n)))
    (hg₁ : HasDerivAt g₁ G₁ t) (hG₁ : G₁ = (r + -(b * d * n)) * g₁ t / t) (h₁ : g₁ t ≠ 0)
    (hg₂ : HasDerivAt g₂ G₂ t) (hG₂ : G₂ = (r + b * d * n) * g₂ t / t) (h₂ : g₂ t ≠ 0)
    (H1 : HasDerivAt Φ₁ (g₁ t * W) t) (H2 : HasDerivAt Φ₂ (g₂ t * W) t) :
    HasDerivAt (fun v => (I.exp (-(a * d)) * P.pow (i * v) r * P.pow (c * P.pow v n) (-(b * d)) *
        ((g₁ v)⁻¹ * 2⁻¹) * Φ₁ v) + I.exp (a * d) * P.pow (i * v) r * P.pow (c * P.pow v n) (b * d) *
        ((g₂ v)⁻¹ * 2⁻¹) * Φ₂ v)
      (P.pow (i * t) r * W * I.fn .cosh (d * (a + b * I.ln (c * P.pow t n)))) t := by
  have k1 := Section06_07_08.hasDerivAt_product_of_monomial_powers_ratio_zero K A h1 h2 (h3 (-(b * d))).1 hg₁ (by rw [hG₁]; ring) h₁
  have k2 := Section06_07_08.hasDerivAt_product_of_monomial_powers_ratio_zero K A h1 h2 (h3 (b * d)).1 hg₂ hG₂ h₂
  have e1 : d * (a + b * I.ln (c * P.pow t n)) = a * d + b * d * I.ln (c * P.pow t n) := by ring
  have e2 : -(b * d) * I.ln (c * P.pow t n) = -(b * d * I.ln (c * P.pow t n)) := by ring
  refine ((((k1.const_mul (I.exp (-(a * d)))).fun_mul H1).fun_add
    ((k2.const_mul (I.exp (a * d))).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [fc.cosh_exp, e1, (h3 _).2, (h3 _).2, e2, fc.exp_add, fc.exp_neg, fc.exp_neg]
    have hX := fc.exp_ne (a * d)
    have hY := fc.exp_ne (b * d * I.ln (c * P.pow t n))
    generalize I.exp (a * d) = X at *
    generalize I.exp (b * d * I.ln (c * P.pow t n)) = Y at *
    field_simp
    ring
  · dsimp only
    ring

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.conditions rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.body rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1.1, this.2.1.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- `F'` is the integrand, where the powers of `x` and of `c x^n` have a value. -/
theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.body ∧ (∀ k, P.powDefined v k) ∧
        ∀ k, P.powDefined (env "c" * P.pow v (env "n")) k ∧ P.pow (env "c" * P.pow v (env "n")) k =
          I.exp (k * I.ln (env "c" * P.pow v (env "n")))) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.conditions F' rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.result rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.integrals := by
  intro env _ t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF'
  simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined v k := fun k => hG.mono fun v h => h.1 k
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined (env "c" * P.pow v (env "n")) k := fun k => hG.mono fun v h => (h.2 k).1
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬P.pow v k = 0 := fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives K A fc hF.1.1.self_of_nhds (hp _).self_of_nhds hG.self_of_nhds.2
    (K.hasDerivAt_pow_div (hp _).self_of_nhds) rfl (h0 _).self_of_nhds
    (K.hasDerivAt_pow_div (hp _).self_of_nhds) rfl (h0 _).self_of_nhds H1 H2

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.heads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.heads], fun E _ => ⟨rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, fun k => .inl h2.2.2, fun k => ⟨.inl h2.1.2,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2.1.2) k).trans (by rw [mul_comm]; rfl)⟩⟩

/-- Powers of `|x|` in place of powers of `x` in the result and in the new integrals: they have a value for both signs
of `x`. -/
def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm : CalculusRule := {rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion with
  id := rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion.id ++ "AbsoluteValueForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  offCutComplex := []}

noncomputable def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm.heads], fun E _ env _ t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionAbsoluteValueForm, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, abs_defined_real] at hF ⊢
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.2.1.1.mono fun v h => K.ne_zero _ _ h
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) k :=
    fun k => hx.mono fun v h => .inl (abs_pos.2 h)
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬(PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) k = 0 :=
    fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined
      (env "c" * (PowerExtension.realWithHeads E).pow v (env "n")) k := fun k => hF.2.1.2.mono fun v h => .inl h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives K A fc hF.1.1.self_of_nhds hF.2.1.1.self_of_nhds
    (fun k => ⟨(hu k).self_of_nhds,
      (Real.rpow_def_of_pos hF.2.1.2.self_of_nhds k).trans (by rw [mul_comm]; rfl)⟩)
    (Section06_07_08.hasDerivAt_abs_rpow hx.self_of_nhds _) rfl (h0 _).self_of_nhds
    (Section06_07_08.hasDerivAt_abs_rpow hx.self_of_nhds _) rfl (h0 _).self_of_nhds H1 H2

end

end OSR.Rubi
