module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules004To005
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticReal

import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real elliptic E with the positive written endpoint scale -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The real formula uses the sign of its written scale, not the discriminant test. -/
def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint : CalculusRule := { rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm with
  id := "integration.rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:4"
  conditions := [.eq (.var "d") (.var "c"),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint.heads : List HeadSemantics :=
  rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.heads

theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint.heads rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hdc, hab0, f0⟩ := hcs
  subst hdc
  obtain ⟨h1, h2, h3⟩ := hF
  have d0 : d ≠ 0 := by
    intro hd
    have h := ne_zero_of_or_pow_neg_one_defined_real h3.self_of_nhds fun h => mul_ne_zero h.1 h.2
    simp [hd] at h
  have hS : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) := h3.mono fun v hv =>
    pos_of_sqrt_ne (left_ne_zero_of_mul (ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2))
  have h : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) ∧ 0 < a + b * Real.sin (e + f * v) := by
    filter_upwards [hS, h1.eventually_nhds] with v p1 p2
    refine ⟨p1, ?_⟩
    by_cases hc : Real.cos (e + f * v) = 0
    · have h4 : Real.sin (e + f * v) = 1 := by
        have := Real.sin_sq_add_cos_sq (e + f * v)
        rw [hc] at this; nlinarith
      rw [h4]; linarith
    · by_cases hb : b = 0
      · simpa [hb] using hab0
      have du : HasDerivAt (fun v => e + f * v) f v := by
        simpa using ((hasDerivAt_id v).const_mul f).const_add e
      exact pos_of_eventually_nonneg_of_hasDerivAt_ne_zero (f := fun v => a + b * Real.sin (e + f * v)) ((du.sin.const_mul b).const_add a)
        (mul_ne_zero hb (mul_ne_zero hc f0)) p2
  have o1 : ∀ v, 0 < Real.sin (e + f * v) → 0 < 1 * Real.sin (e + f * v) := fun v h => by
    rwa [one_mul]
  have hl := h.mono fun v hv => cos_div_one_add_sign_mul_sin_mem_Icc (.inl rfl) (o1 v hv.1)
  have hdF := h.mono fun v hv => realEllipticDomain_arcsin_cos_div_one_add_sin (a := a) (b := b) (.inl rfl) (o1 v hv.1) hab0
    (by rw [one_mul]; exact hv.2)
  have dg := hasDerivAt_arcsin_cos_div_one_add_sin (.inl rfl) (o1 t h.self_of_nhds.1)
  have d0 : d ≠ 0 := by
    intro hd
    have h := ne_zero_of_or_pow_neg_one_defined_real h3.self_of_nhds fun h => mul_ne_zero h.1 h.2
    simp [hd] at h
  have hS := one_sub_mul_sin_arcsin_cos_div_sq (a := a) (b := b) (.inl rfl) (o1 t h.self_of_nhds.1) hab0
  simp only [one_mul] at hl hdF dg hS
  have hl1 := hl.mono fun v hv => hv.1
  have hl2 := hl.mono fun v hv => hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have p1 : 0 < 1 + Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((hasDerivAt_realEllipticE_comp (g := fun v => Real.arcsin (Real.cos (e + f * v) * (1 + Real.sin (e + f * v))⁻¹))
    dg hS).const_mul
    (-(√(a + b) * (f⁻¹ * d⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by dsimp only; ring)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  rw [show d + d * Real.sin (e + f * t) = d * (1 + Real.sin (e + f * t)) by ring]
  nth_rw 1 [← q1]
  generalize √(a + b * Real.sin (e + f * t)) = Y at *
  generalize √(a + b) = Z at *
  generalize √(1 + Real.sin (e + f * t)) = X at *
  field_simp
  rw [Real.sqrt_sq r1.le, ← sq, q1]


/-- A point with `a² > b²`, outside the inherited discriminant selector. -/
noncomputable def ellipticESineEndpointSample (s : String) : ℝ :=
  if s = "a" then 2 else if s = "e" then Real.pi / 2 else 1

theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint_instance :
    let r := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint
    (∀ c ∈ r.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real ellipticESineEndpointSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update ellipticESineEndpointSample "x" 0) r.body := by
  have hs : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormWithPositiveEndpoint, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm, ellipticESineEndpointSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update, hs, Toolkit.intValue_real_two]

end OSR.Rubi
