module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticReal

import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real elliptic F with the positive written endpoint scale

Write `s = d sin(e+fx)` with `d² = 1`. The source square roots require
`s > 0` and `a + bd s > 0` locally. The written normalization uses
`a+bd`, not the discriminant of the pair of affine factors. In particular,
`a > |b|` no longer routes a defined instance away from this formula.

The elliptic path starts at zero and its radicand is affine in the squared
sine of the path angle. Positivity at the endpoint and at zero controls
that entire path; no restriction on the sign of the elliptic parameter is
needed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The real formula uses the sign of its written scale, not the discriminant test. -/
def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint : CalculusRule := { rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
  id := "integration.rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:80"
  conditions := [.eq (.pow (.var "d") (.int 2)) (.int 1),
    .gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint.heads : List HeadSemantics :=
  rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads

theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint.heads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hd, hab0, f0⟩ := hcs
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have eb : ∀ u, a + b * Real.sin u = a + b * d * (d * Real.sin u) := fun u => by
    linear_combination (-b * Real.sin u) * hd2
  simp only [eb] at *
  have h : ∀ᶠ v in 𝓝 t, 0 < d * Real.sin (e + f * v) ∧
      0 < a + b * d * (d * Real.sin (e + f * v)) := hF.2.mono fun v hv => by
    have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), pos_of_sqrt_ne (left_ne_zero_of_mul this)⟩
  have hl1 := h.mono fun v hv => (cos_div_one_add_sign_mul_sin_mem_Icc hd hv.1).1
  have hl2 := h.mono fun v hv => (cos_div_one_add_sign_mul_sin_mem_Icc hd hv.1).2
  have hdF := h.mono fun v hv => realEllipticDomain_arcsin_cos_div_one_add_sin hd hv.1 hab0 hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + d * Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have dg := hasDerivAt_arcsin_cos_div_one_add_sin hd pS
  have hS := one_sub_mul_sin_arcsin_cos_div_sq hd pS hab0
  have p1 : 0 < 1 + d * Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((hasDerivAt_realEllipticF_comp (g := fun v => Real.arcsin (Real.cos (e + f * v) * (1 + d * Real.sin (e + f * v))⁻¹))
    hdF.self_of_nhds dg hS).const_mul
    (-(2 * d * ((√(a + b * d))⁻¹ * f⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by dsimp only; ring)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  generalize √(a + b * d * (d * Real.sin (e + f * t))) = Y at *
  generalize √(a + b * d) = Z at *
  field_simp
  rw [hd2, Real.sq_sqrt zero_le_two, mul_one]


/-- A point with `a² > b²`, outside the inherited discriminant selector. -/
noncomputable def ellipticFSineEndpointSample (s : String) : ℝ :=
  if s = "a" then 2 else if s = "e" then Real.pi / 2 else 1

theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint_instance :
    let r := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint
    (∀ c ∈ r.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real ellipticFSineEndpointSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update ellipticFSineEndpointSample "x" 0) r.body := by
  have hs : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormWithPositiveEndpoint, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, ellipticFSineEndpointSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update, hs, Toolkit.intValue_real_two]

end OSR.Rubi
