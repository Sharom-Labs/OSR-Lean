module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules023To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticWrittenDomain
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Shifted half-angle elliptic primitives on the real written path

Only the endpoint used in the square-root prefactor must be positive.
The literal real EllipticE or EllipticF path tests the shifted phase,
so the opposite endpoint imposes no separate parameter condition.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem sine_half_angle_radicand {a b u : ℝ} (h : 0 < a + b) :
    a + b * Real.sin u = (a + b) * (1 - 2 * b * (a + b)⁻¹ * Real.sin (2⁻¹ * (u - Real.pi * 2⁻¹)) ^ 2) := by
  have H := (EllipticIntegralDerivativeLaws.real (HeadInterpretation.ofList [])).sin_sub u
  dsimp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at H
  rw [H]
  field_simp [h.ne']; ring

private theorem sine_other_half_angle_radicand {a b u : ℝ} (h : 0 < a - b) :
    a + b * Real.sin u = (a - b) * (1 - (-2) * b * (a - b)⁻¹ * Real.sin (2⁻¹ * (u + Real.pi * 2⁻¹)) ^ 2) := by
  have H := (EllipticIntegralDerivativeLaws.real (HeadInterpretation.ofList [])).sin_add u
  dsimp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at H
  rw [H]
  field_simp [h.ne']; ring

private theorem half_angle_affine (c d t : ℝ) : (2 : ℝ)⁻¹ * (c + d * t) = 2⁻¹ * c + (2⁻¹ * d) * t := by ring

/-- The written elliptic E at the positive sine endpoint, restricted only to its real path. -/
def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.app2 .add (.var "a") (.var "b")) (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticE]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticE_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real,
      realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ⊢
    have hp : 0 < a + b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have q := Real.sqrt_pos.2 hp
    obtain ⟨s, h⟩ := elliptic_path_near_zero (2⁻¹ * (c - Real.pi * 2⁻¹)) (2⁻¹ * d) (2 * b * (a + b)⁻¹)
      (mul_ne_zero (inv_ne_zero (by norm_num)) hd)
    refine ⟨s, h.mono fun v hv => ?_⟩
    have hrad := sine_half_angle_radicand (u := c + d * v) hp
    rw [show 2⁻¹ * ((c + d * v) - Real.pi * 2⁻¹) = 2⁻¹ * (c - Real.pi * 2⁻¹) + (2⁻¹ * d) * v by ring] at hrad
    have p := real_sqrt_of_elliptic_radicand hp hv.pos.le hrad
    exact ⟨p.1, ⟨hp.le, .inl hd⟩, .inl hp.ne', .inr (by convert hv using 2; ring)⟩
  · intro E hE env hc t ht
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
    have hp : 0 < a + b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have H := hasDerivAt_realEllipticE_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hd) hp
      (show RealEllipticEDomain (2⁻¹ * (c - Real.pi * 2⁻¹) + (2⁻¹ * d) * t) (2 * b * (a + b)⁻¹) by
        convert ht.2.2 using 2; ring)
      (show a + b * Real.sin (c + d * t) = (a + b) * _ by
        rw [← half_angle_affine]; convert sine_half_angle_radicand hp using 4; ring)
    convert H using 1
    funext x
    rw [← half_angle_affine]
    have hcoef : 2 * √(a + b) * d⁻¹ = √(a + b) * (2⁻¹ * d)⁻¹ := by field_simp [hd, (Real.sqrt_pos.2 hp).ne']
    rw [hcoef]
    congr 2; ring


/-- The written elliptic E at the negative sine endpoint, restricted only to its real path. -/
def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticE]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticE_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real,
      realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ⊢
    have hp : 0 < a - b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have q := Real.sqrt_pos.2 hp
    obtain ⟨s, h⟩ := elliptic_path_near_zero (2⁻¹ * (c + Real.pi * 2⁻¹)) (2⁻¹ * d) ((-2) * b * (a - b)⁻¹)
      (mul_ne_zero (inv_ne_zero (by norm_num)) hd)
    refine ⟨s, h.mono fun v hv => ?_⟩
    have hrad := sine_other_half_angle_radicand (u := c + d * v) hp
    rw [show 2⁻¹ * ((c + d * v) + Real.pi * 2⁻¹) = 2⁻¹ * (c + Real.pi * 2⁻¹) + (2⁻¹ * d) * v by ring] at hrad
    have p := real_sqrt_of_elliptic_radicand hp hv.pos.le hrad
    exact ⟨p.1, ⟨sub_nonneg.mp hp.le, .inl hd⟩, .inl hp.ne', .inr (by convert hv using 2 <;> ring1)⟩
  · intro E hE env hc t ht
    have H := EllipticEHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
    have hp : 0 < a - b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have H := hasDerivAt_realEllipticE_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hd) hp
      (show RealEllipticEDomain (2⁻¹ * (c + Real.pi * 2⁻¹) + (2⁻¹ * d) * t) ((-2) * b * (a - b)⁻¹) by
        convert ht.2.2 using 2 <;> ring1)
      (show a + b * Real.sin (c + d * t) = (a - b) * _ by
        rw [← half_angle_affine]; convert sine_other_half_angle_radicand hp using 4; ring)
    convert H using 1
    funext x
    rw [← half_angle_affine]
    have hcoef : 2 * √(a - b) * d⁻¹ = √(a - b) * (2⁻¹ * d)⁻¹ := by field_simp [hd, (Real.sqrt_pos.2 hp).ne']
    simp only [← sub_eq_add_neg, neg_mul, neg_neg]
    rw [hcoef]
    congr 2; ring


/-- The written elliptic F at the positive sine endpoint, restricted only to its real path. -/
def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.app2 .add (.var "a") (.var "b")) (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticF]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticF_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real,
      realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ⊢
    have hp : 0 < a + b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have q := Real.sqrt_pos.2 hp
    obtain ⟨s, h⟩ := elliptic_path_near_zero (2⁻¹ * (c - Real.pi * 2⁻¹)) (2⁻¹ * d) (2 * b * (a + b)⁻¹)
      (mul_ne_zero (inv_ne_zero (by norm_num)) hd)
    refine ⟨s, h.mono fun v hv => ?_⟩
    have hrad := sine_half_angle_radicand (u := c + d * v) hp
    rw [show 2⁻¹ * ((c + d * v) - Real.pi * 2⁻¹) = 2⁻¹ * (c - Real.pi * 2⁻¹) + (2⁻¹ * d) * v by ring] at hrad
    have p := real_sqrt_of_elliptic_radicand hp hv.pos.le hrad
    have he : √(a + b * Real.sin (c + d * v)) ≠ 0 := by
      rw [p.2]; exact mul_ne_zero q.ne' (Real.sqrt_pos.2 hv.pos).ne'
    exact ⟨⟨p.1, .inl he⟩, ⟨hp.le, .inl ⟨hd, q.ne'⟩⟩, .inl hp.ne',
      by convert hv using 2; ring⟩
  · intro E hE env hc t ht
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
    have hp : 0 < a + b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have H := hasDerivAt_realEllipticF_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hd) hp
      (show RealEllipticDomain (2⁻¹ * (c - Real.pi * 2⁻¹) + (2⁻¹ * d) * t) (2 * b * (a + b)⁻¹) by
        convert ht.2.2 using 2; ring)
      (show a + b * Real.sin (c + d * t) = (a + b) * _ by
        rw [← half_angle_affine]; convert sine_half_angle_radicand hp using 4; ring)
    convert H using 1
    funext x
    rw [← half_angle_affine]
    have hcoef : 2 * ((√(a + b))⁻¹ * d⁻¹) = (2⁻¹ * d * √(a + b))⁻¹ := by field_simp [hd, (Real.sqrt_pos.2 hp).ne']
    rw [hcoef]
    congr 2; ring


/-- The written elliptic F at the negative sine endpoint, restricted only to its real path. -/
def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath : CalculusRule :=
  { rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25"
    offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.result)]
    conditions := [.gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.heads : List HeadSemantics := [ellipticF]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath_holds_real :
    rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticF_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, pow_defined_iff_real,
      realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ⊢
    have hp : 0 < a - b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have q := Real.sqrt_pos.2 hp
    obtain ⟨s, h⟩ := elliptic_path_near_zero (2⁻¹ * (c + Real.pi * 2⁻¹)) (2⁻¹ * d) ((-2) * b * (a - b)⁻¹)
      (mul_ne_zero (inv_ne_zero (by norm_num)) hd)
    refine ⟨s, h.mono fun v hv => ?_⟩
    have hrad := sine_other_half_angle_radicand (u := c + d * v) hp
    rw [show 2⁻¹ * ((c + d * v) + Real.pi * 2⁻¹) = 2⁻¹ * (c + Real.pi * 2⁻¹) + (2⁻¹ * d) * v by ring] at hrad
    have p := real_sqrt_of_elliptic_radicand hp hv.pos.le hrad
    have he : √(a + b * Real.sin (c + d * v)) ≠ 0 := by
      rw [p.2]; exact mul_ne_zero q.ne' (Real.sqrt_pos.2 hv.pos).ne'
    exact ⟨⟨p.1, .inl he⟩, ⟨sub_nonneg.mp hp.le, .inl ⟨hd, q.ne'⟩⟩, .inl hp.ne',
      by convert hv using 2 <;> ring1⟩
  · intro E hE env hc t ht
    have H := EllipticFHeadHasItsMeaning.real hE
    simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, H.dom, H.val, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
    have hp : 0 < a - b := by simpa [sub_eq_add_neg] using hc.1
    have hd := hc.2
    have H := hasDerivAt_realEllipticF_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hd) hp
      (show RealEllipticDomain (2⁻¹ * (c + Real.pi * 2⁻¹) + (2⁻¹ * d) * t) ((-2) * b * (a - b)⁻¹) by
        convert ht.2.2 using 2 <;> ring1)
      (show a + b * Real.sin (c + d * t) = (a - b) * _ by
        rw [← half_angle_affine]; convert sine_other_half_angle_radicand hp using 4; ring)
    convert H using 1
    funext x
    rw [← half_angle_affine]
    have hcoef : 2 * ((√(a - b))⁻¹ * d⁻¹) = (2⁻¹ * d * √(a - b))⁻¹ := by field_simp [hd, (Real.sqrt_pos.2 hp).ne']
    simp only [← sub_eq_add_neg, neg_mul, neg_neg]
    rw [hcoef]
    congr 2; ring

set_option linter.unusedSimpArgs false in
/-- The opposite endpoint is negative, but the written amplitude is zero. -/
theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticE.sym, ellipticE.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 1 else if s = "b" then 2 else
      if s = "c" then Real.pi / 2 else 0
    let r := rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.rpow_neg_one, HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning,
    ellipticE, RealEllipticEDomain, RealEllipticDomain, intValue?_eq_some_iff, Real.sin_neg,
    div_eq_mul_inv, ← add_assoc]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num


set_option linter.unusedSimpArgs false in
/-- The opposite endpoint is negative, but the written amplitude is zero. -/
theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticE.sym, ellipticE.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 1 else if s = "b" then -2 else
      if s = "c" then -Real.pi / 2 else 0
    let r := rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.rpow_neg_one, HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning,
    ellipticE, RealEllipticEDomain, RealEllipticDomain, intValue?_eq_some_iff, Real.sin_neg,
    div_eq_mul_inv, ← add_assoc]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num


set_option linter.unusedSimpArgs false in
/-- The opposite endpoint is negative, but the written amplitude is zero. -/
theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticF.sym, ellipticF.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 1 else if s = "b" then 2 else
      if s = "c" then Real.pi / 2 else 0
    let r := rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.rpow_neg_one, HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning,
    ellipticF, RealEllipticEDomain, RealEllipticDomain, intValue?_eq_some_iff, Real.sin_neg,
    div_eq_mul_inv, ← add_assoc]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num


set_option linter.unusedSimpArgs false in
/-- The opposite endpoint is negative, but the written amplitude is zero. -/
theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath_instance_real :
    let E := HeadInterpretation.ofList [(ellipticF.sym, ellipticF.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 1 else if s = "b" then -2 else
      if s = "c" then -Real.pi / 2 else 0
    let r := rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body ∧
      ∀ e ∈ r.offCutReal, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
        0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  norm_num [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormOnWrittenPath, rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    pow_defined_iff_real, realWithHeads_pow, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    RealPowerIsDefined, Real.rpow_neg_one, HeadInterpretation.headDefined, HeadInterpretation.ofList, lookupMeaning,
    ellipticF, RealEllipticEDomain, RealEllipticDomain, intValue?_eq_some_iff, Real.sin_neg,
    div_eq_mul_inv, ← add_assoc]
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num


end OSR.Rubi
