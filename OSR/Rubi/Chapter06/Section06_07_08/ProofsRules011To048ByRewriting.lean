module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: powers of hyperbolic functions of `d (a + b ln x)`

With `X = e^(d (a + b ln x))` and `w = 1 ∓ X⁻²`, `sinh = X w / 2` and `csch = 2 / (X w)` (`cosh` and `sech` with
the other sign).  So `sinh^p / (x^(b d p) w^p)` has the derivative `0`, and it is taken out of the integral.
Over ℂ the branch cuts of `x^(b d p)` and `w^p` are left out. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

variable (I P) in
/-- `ln` is differentiable at `v`, and every power of `v` has its value `e^(q ln v)`. -/
def Section06_07_08.HasExponentialPowers (v : 𝕜) : Prop :=
  (v ≠ 0 ∧ HasDerivAt I.ln v⁻¹ v) ∧ ∀ q, P.powDefined v q ∧ P.pow v q = I.exp (q * I.ln v)

theorem Section06_07_08.HasExponentialPowers.real {E : HeadInterpretation ℝ} {v : ℝ} (h : 0 < v) :
    HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v :=
  ⟨⟨h.ne', Real.hasDerivAt_log h.ne'⟩, fun q => ⟨.inl h, (Real.rpow_def_of_pos h q).trans (by rw [mul_comm]; rfl)⟩⟩

theorem Section06_07_08.HasExponentialPowers.complex {E : HeadInterpretation ℂ} {v : ℂ} (h : v ∈ Complex.slitPlane) :
    HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v :=
  ⟨⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩, fun q => ⟨.inl h,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans (by rw [mul_comm]; rfl)⟩⟩

/-- `S^p / (w^p e^(q p l))` is constant where `S' / S = w' / w + q / t`. -/
theorem Section06_07_08.hasDerivAt_power_div_exponential_power_zero (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) {S w l : 𝕜 → 𝕜} {S' w' t p q : 𝕜} (ht : t ≠ 0)
    (hS : HasDerivAt S S' t) (hw : HasDerivAt w w' t) (hl : HasDerivAt l t⁻¹ t) (h1 : P.powDefined (S t) p)
    (h2 : P.powDefined (w t) p) (h3 : P.pow (w t) p ≠ 0)
    (h : S' * w t = S t * (q * t⁻¹ * w t + w')) :
    HasDerivAt (fun v => P.pow (S v) p * ((P.pow (w v) p)⁻¹ * (I.exp (q * p * l v))⁻¹)) 0 t := by
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have hE := fc.exp_ne (q * p * l t)
  have h' : S' = S t * (q * t⁻¹ * w t + w') / w t := by rw [← h, mul_div_cancel_right₀ _ hw0]
  subst h'
  refine ((K.hasDerivAt_comp_div h1 hS).fun_mul (((K.hasDerivAt_comp_div h2 hw).fun_inv h3).fun_mul
    (((fc.exp _).comp t (hl.const_mul (q * p))).fun_inv hE))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `S^p w^p / e^(-q p l)` is constant where `S' / S = -(w' / w + q / t)`. -/
theorem Section06_07_08.hasDerivAt_power_mul_power_div_exponential_zero (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) {S w l : 𝕜 → 𝕜} {S' w' t p q : 𝕜} (ht : t ≠ 0)
    (hS : HasDerivAt S S' t) (hw : HasDerivAt w w' t) (hl : HasDerivAt l t⁻¹ t) (h1 : P.powDefined (S t) p)
    (h2 : P.powDefined (w t) p) (h : S' * w t = -(S t * (q * t⁻¹ * w t + w'))) :
    HasDerivAt (fun v => P.pow (S v) p * P.pow (w v) p * (I.exp (-(q * p) * l v))⁻¹) 0 t := by
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have hE := fc.exp_ne (-(q * p) * l t)
  have h' : S' = -(S t * (q * t⁻¹ * w t + w')) / w t := by rw [← h, mul_div_cancel_right₀ _ hw0]
  subst h'
  refine (((K.hasDerivAt_comp_div h1 hS).fun_mul (K.hasDerivAt_comp_div h2 hw)).fun_mul
    (((fc.exp _).comp t (hl.const_mul (-(q * p)))).fun_inv hE)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `w = 1 + ε X⁻²` with `X = e^(d (a + b ln v))`, and its derivative. -/
theorem Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq (fc : TrigAndExpLaws I) (ε a b d : 𝕜) {t : 𝕜} (ht : HasDerivAt I.ln t⁻¹ t) :
    HasDerivAt (fun v => 1 + ε * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹)
      (-(2 * ε * (b * d) * t⁻¹ * (I.exp (d * (a + b * I.ln t)) ^ 2)⁻¹)) t := by
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have h := (fc.exp _).comp t (((ht.const_mul b).const_add a).const_mul d)
  refine ((((h.fun_pow 2).fun_inv (pow_ne_zero 2 hE)).const_mul ε).const_add 1).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

theorem Section06_07_08.exp_two_mul (fc : TrigAndExpLaws I) (u : 𝕜) : I.exp (2 * u) = I.exp u ^ 2 := by rw [two_mul, fc.exp_add, sq]

/-- The new base in terms of `X`. -/
theorem Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq (fc : TrigAndExpLaws I) {v : 𝕜} (h : HasExponentialPowers I P v) (a b d : 𝕜) :
    (P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹ = (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := by
  rw [(h.2 _).2, ← mul_inv, ← fc.exp_add, ← exp_two_mul fc]
  congr 2
  ring

theorem Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq (fc : TrigAndExpLaws I) {v : 𝕜} (h : HasExponentialPowers I P v) (a b d : 𝕜) :
    I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)) = (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := by
  rw [(h.2 _).2, ← fc.exp_add, ← exp_two_mul fc, ← fc.exp_neg]
  congr 1
  ring

/-- `w` varies with `x`. -/
theorem Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq {E : HeadInterpretation ℂ} {f : ℂ → ℂ} {ε a b d t : ℂ} (hε : ε ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane)
    (h : ∀ v ∈ Complex.slitPlane, f v = 1 + ε * ((FieldInterpretation.complex.withHeadInterpretation E).exp
      (d * (a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2)⁻¹) : HasNonzeroDerivativeNear t f :=
  ⟨_, nhdsWithin_le_nhds <| (eventually_eventually_nhds.2 ht).mono fun v hv =>
    have h0 := Complex.slitPlane_ne_zero hv.self_of_nhds
    ⟨(hasDerivAt_one_add_mul_inv_exp_sq (TrigAndExpLaws.complexWithHeads E) ε a b d (Complex.hasDerivAt_log hv.self_of_nhds)).congr_of_eventuallyEq
      (hv.mono h), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hε)
        (mul_ne_zero hb hd)) (inv_ne_zero h0)) (inv_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))))⟩⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + -((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.conditions F' rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.result rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, fc.sinh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v))) p * ((P.pow (1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_div_exponential_power_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, fc.sinh_def] at h
  obtain ⟨h0, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_eq_pos_mul_real (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.sinh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ - (Real.exp _)⁻¹) * _ = _
    field_simp
    ring)
  exact hw

theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.conditions rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.body rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2, fc.exp_ne]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv]
    simp [evalWithPowers, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers, K.pow_neg_one] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + ((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.conditions F' rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.result rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, fc.cosh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v))) p * ((P.pow (1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_div_exponential_power_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + ((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, fc.cosh_def] at h
  obtain ⟨h0, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_eq_pos_mul_real (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.cosh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ + (Real.exp _)⁻¹) * _ = _
    field_simp)
  exact hw

theorem rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.conditions rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.body rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2, fc.exp_ne]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv]
    simp [evalWithPowers, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule012PowerOfCoshOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers, K.pow_neg_one] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + -((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.conditions F' rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.result rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, fc.sinh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF.2, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v))) p * ((P.pow (1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_div_exponential_power_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, fc.sinh_def] at h
  obtain ⟨-, h0, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_eq_pos_mul_real (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.sinh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ - (Real.exp _)⁻¹) * _ = _
    field_simp
    ring)
  exact hw

theorem rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.conditions rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.body rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2, fc.exp_ne]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv]
    simp [evalWithPowers, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule023XPowerTimesPowerOfSinhOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers, K.pow_neg_one] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + ((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.conditions F' rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.result rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, fc.cosh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF.2, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v))) p * ((P.pow (1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_div_exponential_power_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + ((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, fc.cosh_def] at h
  obtain ⟨-, h0, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_eq_pos_mul_real (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.cosh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ + (Real.exp _)⁻¹) * _ = _
    field_simp)
  exact hw

theorem rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.conditions rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.body rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2, fc.exp_ne]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.inv_pow_mul_inv_exp_eq_inv_exp_sq fc hv]
    simp [evalWithPowers, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule024XPowerTimesPowerOfCoshOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers, K.pow_neg_one] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + (I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.conditions F' rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.result rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .cosh (d * (a + b * I.ln t)) ≠ 0 := fc.sech_ne _ hF.1.2.self_of_nhds
  have hs := ((fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .sech u = (I.fn .cosh u)⁻¹ := fc.sech_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_mul_power_div_exponential_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.cosh_exp] at hc ⊢
      rw [fc.sinh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X + X⁻¹) * 2⁻¹ = (X ^ 2 + 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + (I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_mul_eq_pos_real (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.sech_ne _ h1
    have e := fc.cosh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ + (Real.exp _)⁻¹) * _ at e
    rw [show (FieldInterpretation.real.withHeadInterpretation E).fn .sech _ = _ from fc.sech_eq _]
    change (FieldInterpretation.real.withHeadInterpretation E).fn .cosh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (FieldInterpretation.real.withHeadInterpretation E).ln v = Real.log v from rfl]
    have e1 : 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).fn .cosh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
    rw [e1]
    field_simp)
  exact hw

theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.conditions rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.body rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv]
    simp [evalWithPowers]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + -(I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.conditions F' rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.result rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .sinh (d * (a + b * I.ln t)) ≠ 0 := fc.csch_ne _ hF.1.2.self_of_nhds
  have hs := ((fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .csch u = (I.fn .sinh u)⁻¹ := fc.csch_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_mul_power_div_exponential_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.sinh_exp] at hc ⊢
      rw [fc.cosh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X - X⁻¹) * 2⁻¹ = (X ^ 2 - 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_mul_eq_pos_real (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.csch_ne _ h1
    have e := fc.sinh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ - (Real.exp _)⁻¹) * _ at e
    rw [show (FieldInterpretation.real.withHeadInterpretation E).fn .csch _ = _ from fc.csch_eq _]
    change (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (FieldInterpretation.real.withHeadInterpretation E).ln v = Real.log v from rfl]
    have e1 : 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
      ring
    rw [e1]
    field_simp)
  exact hw

theorem rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.conditions rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.body rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv]
    simp [evalWithPowers]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule042PowerOfCschOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + (I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.conditions F' rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.result rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF.2, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .cosh (d * (a + b * I.ln t)) ≠ 0 := fc.sech_ne _ hF.2.1.2.self_of_nhds
  have hs := ((fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .sech u = (I.fn .cosh u)⁻¹ := fc.sech_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_mul_power_div_exponential_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.cosh_exp] at hc ⊢
      rw [fc.sinh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X + X⁻¹) * 2⁻¹ = (X ^ 2 + 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + (I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers] at h
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_mul_eq_pos_real (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.sech_ne _ h1
    have e := fc.cosh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ + (Real.exp _)⁻¹) * _ at e
    rw [show (FieldInterpretation.real.withHeadInterpretation E).fn .sech _ = _ from fc.sech_eq _]
    change (FieldInterpretation.real.withHeadInterpretation E).fn .cosh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (FieldInterpretation.real.withHeadInterpretation E).ln v = Real.log v from rfl]
    have e1 : 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).fn .cosh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
    rw [e1]
    field_simp)
  exact hw

theorem rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.conditions rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.body rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv]
    simp [evalWithPowers]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.heads rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule047XPowerTimesPowerOfSechOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (fc : TrigAndExpLaws I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F' →
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.body ∧ evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.body ∧ Section06_07_08.HasExponentialPowers I P v ∧
        P.powDefined (1 + -(I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.conditions F' rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.result rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF.2, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, Section06_07_08.HasExponentialPowers I P v → 1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .sinh (d * (a + b * I.ln t)) ≠ 0 := fc.csch_ne _ hF.2.1.2.self_of_nhds
  have hs := ((fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .csch u = (I.fn .sinh u)⁻¹ := fc.csch_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (Section06_07_08.hasDerivAt_power_mul_power_div_exponential_zero K fc ht hs (Section06_07_08.hasDerivAt_one_add_mul_inv_exp_sq fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.sinh_exp] at hc ⊢
      rw [fc.cosh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X - X⁻¹) * 2⁻¹ = (X ^ 2 - 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers] at h
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := h
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := powDefined_of_mul_eq_pos_real (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.csch_ne _ h1
    have e := fc.sinh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ - (Real.exp _)⁻¹) * _ at e
    rw [show (FieldInterpretation.real.withHeadInterpretation E).fn .csch _ = _ from fc.csch_eq _]
    change (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (FieldInterpretation.real.withHeadInterpretation E).ln v = Real.log v from rfl]
    have e1 : 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
      ring
    rw [e1]
    field_simp)
  exact hw

theorem rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.conditions rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.body rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_one_add_mul_inv_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_neg_mul_pow_neg_eq_inv_exp_linear_in_log_sq fc hv]
    simp [evalWithPowers]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.heads rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine rubi06_07_08Rule048XPowerTimesPowerOfCschOfLinearInLogRewriting_holds_of_laws (.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (.complexWithHeads E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [evalWithPowers] at h2
  exact ⟨h1, evalWithPowers_undefinedOnBranchCutsOf _ _, .complex h2.2.2, .inl h2.1.2⟩

end

end OSR.Rubi
