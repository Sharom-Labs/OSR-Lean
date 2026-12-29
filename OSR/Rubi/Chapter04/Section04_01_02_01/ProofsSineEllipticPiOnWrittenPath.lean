module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To074
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticWrittenDomain
import OSR.Toolkit.RealPowers

@[expose] public noncomputable section

/-! The third-kind elliptic primitives at the two sine endpoints. Only the
written scale and the path of the shifted half-angle are restrictions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology Set

private theorem elliptic_pi_path_near_zero (e f n m : ℝ) (hf : f ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, RealEllipticPiDomain n (e + f * v) m := by
  let s := -e / f
  have hs : e + f * s = 0 := by dsimp [s]; field_simp; ring
  have hφ : ContinuousAt (fun v : ℝ => e + f * v) s := by fun_prop
  have hr (q : ℝ) : ContinuousAt (fun v : ℝ => 1 - q * Real.sin (e + f * v) ^ 2) s := by fun_prop
  refine ⟨s, ?_⟩
  filter_upwards [hφ.eventually (Ioo_mem_nhds (show -(Real.pi / 2) < e + f * s by rw [hs]; linarith [Real.pi_pos])
    (show e + f * s < Real.pi / 2 by rw [hs]; linarith [Real.pi_pos])),
    (hr n).eventually (lt_mem_nhds (a := 0) (by simp [hs])),
    (hr m).eventually (lt_mem_nhds (a := 0) (by simp [hs]))] with v hv hn hm
  exact ⟨realEllipticDomain_of_abs_le hv.1.le hv.2.le hm, hn.ne', fun _ => abs_lt.2 hv⟩

private theorem written_pi_source_factors {A D n m φ w s : ℝ} (hA : A ≠ 0) (hD : 0 < D)
    (hp : RealEllipticPiDomain n φ m) (hw : w = A * (1 - n * Real.sin φ ^ 2))
    (hs : s = D * (1 - m * Real.sin φ ^ 2)) : 0 ≤ s ∧ w ≠ 0 ∧ √s ≠ 0 := by
  have h := mul_pos hD hp.1.pos
  rw [← hs] at h
  exact ⟨h.le, hw ▸ mul_ne_zero hA hp.2.1, (Real.sqrt_pos.2 h).ne'⟩

private theorem hasDerivAt_realEllipticPi_scaled_affine {e f A D n m t w s : ℝ}
    (hf : f ≠ 0) (hA : A ≠ 0) (hD : 0 < D) (hp : RealEllipticPiDomain n (e + f * t) m)
    (hw : w = A * (1 - n * Real.sin (e + f * t) ^ 2))
    (hs : s = D * (1 - m * Real.sin (e + f * t) ^ 2)) :
    HasDerivAt (fun x => (f * A * √D)⁻¹ * realEllipticPi n (e + f * x) m) (w * √s)⁻¹ t := by
  have h := (hasDerivAt_realEllipticPi hp).comp t (((hasDerivAt_id' t).const_mul f).const_add e)
  refine (h.const_mul _).congr_deriv ?_
  rw [hw, (real_sqrt_of_elliptic_radicand hD hp.1.pos.le hs).2]
  have hN := hp.2.1
  have hM := (Real.sqrt_pos.2 hp.1.pos).ne'
  have hD0 := (Real.sqrt_pos.2 hD).ne'
  field_simp

private theorem sine_pi_half_angle_factor (plus : Bool) {a b u : ℝ}
    (h : a + (if plus then b else -b) ≠ 0) :
    a + b * Real.sin u = (a + (if plus then b else -b)) *
      (1 - (if plus then 2 else -2) * b * (a + (if plus then b else -b))⁻¹ *
        Real.sin (2⁻¹ * (u + if plus then -(Real.pi * 2⁻¹) else Real.pi * 2⁻¹)) ^ 2) := by
  let E : HeadInterpretation ℝ := .none
  cases plus
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [show Real.sin u = -1 + 2 * Real.sin (2⁻¹ * (u + Real.pi * 2⁻¹)) ^ 2 from
      (EllipticIntegralDerivativeLaws.real E).sin_add u]
    field_simp; ring
  · simp only [ite_true] at h ⊢
    rw [show Real.sin u = 1 - 2 * Real.sin (2⁻¹ * (u - Real.pi * 2⁻¹)) ^ 2 from
      (EllipticIntegralDerivativeLaws.real E).sin_sub u, sub_eq_add_neg]
    field_simp; ring

/-- The printed third-kind elliptic integral from the positive sine endpoint. -/
def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath : CalculusRule := { rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate with
  id := "integration.rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:72"
  offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate.result)]
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "a") (.var "b")) (.int 0), .gt (.app2 .add (.var "c") (.var "d")) (.int 0)] }

noncomputable def rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.heads : List HeadSemantics := [ellipticPi]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 900000 in
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath_holds_real :
    rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticPi_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have hdom n φ m := (ReadsPi.real hE n φ m).2
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      evalArgumentsWithPowers, DefinedArgumentsWithPowers, hdom, pow_defined_iff_real, realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ⊢
    obtain ⟨hf,hA,hD⟩ := hc
    have hD0 := (Real.sqrt_pos.2 hD).ne'
    obtain ⟨t, h⟩ := elliptic_pi_path_near_zero (2⁻¹ * (e + -(Real.pi * 2⁻¹))) (2⁻¹ * f) (2 * b * (a + b)⁻¹) (2 * d * (c + d)⁻¹)
      (mul_ne_zero (inv_ne_zero (by norm_num)) hf)
    refine ⟨t, h.mono fun v hv => ?_⟩
    have hp : RealEllipticPiDomain (2 * b * (a + b)⁻¹) (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (2 * d * (c + d)⁻¹) := by
      convert hv using 2; ring
    have hW := sine_pi_half_angle_factor true (u := e+f*v) hA
    have hS := sine_pi_half_angle_factor true (u := e+f*v) hD.ne'
    simp only [Bool.false_eq_true, ite_true, ite_false] at hW hS
    rw [show 2⁻¹ * (e+f*v+-(Real.pi * 2⁻¹)) = 2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v) by ring] at hW hS
    have hh := written_pi_source_factors hA hD hp hW hS
    exact ⟨⟨hh.1, .inl hh.2⟩, ⟨⟨hD.le, .inl ⟨⟨hf,hA⟩,hD0⟩⟩,
      ⟨.inl hA, .inl hD.ne'⟩, by convert hp using 2 <;> ring⟩⟩
  · intro E hE env hc t ht
    have hdom n φ m := (ReadsPi.real hE n φ m).2
    have hval n φ m := (ReadsPi.real hE n φ m).1
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, hdom, hval, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ht ⊢
    obtain ⟨hf,hA,hD⟩ := hc
    have hD0 := (Real.sqrt_pos.2 hD).ne'
    have hp : RealEllipticPiDomain (2 * b * (a + b)⁻¹) (2⁻¹ * (e + -(Real.pi * 2⁻¹)) + (2⁻¹ * f) * t) (2 * d * (c + d)⁻¹) := by
      convert ht.2.2 using 2; ring
    have hW := sine_pi_half_angle_factor true (u := e+f*t) hA
    have hS := sine_pi_half_angle_factor true (u := e+f*t) hD.ne'
    simp only [Bool.false_eq_true, ite_true, ite_false] at hW hS
    rw [show 2⁻¹ * (e+f*t+-(Real.pi * 2⁻¹)) = 2⁻¹ * (e + -(Real.pi * 2⁻¹)) + (2⁻¹ * f) * t by ring] at hW hS
    have hh := hasDerivAt_realEllipticPi_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hf) hA hD hp
      hW hS
    convert hh using 1
    all_goals try exact (mul_inv_rev _ _).symm
    funext x
    have hcoef : 2 * ((√(c + d))⁻¹ * ((a + b)⁻¹ * f⁻¹)) = (2⁻¹ * f * (a + b) * √(c + d))⁻¹ := by
      field_simp [hf,hA,hD0]
    rw [hcoef]
    congr 2; norm_num; ring

/-- The printed third-kind elliptic integral from the negative sine endpoint. -/
def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath : CalculusRule := { rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate with
  id := "integration.rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:73"
  offCutReal := [.app2 .add (.int 1) (.app2 .mul (.int 0) rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate.result)]
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0), .gt (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 0)] }

noncomputable def rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.heads : List HeadSemantics := [ellipticPi]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 900000 in
theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath_holds_real :
    rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine antiderivative_on_written_domain ⟨rfl, rfl, rfl⟩ ellipticPi_allHeadsHaveMeaning_real ?_ ?_
  · intro E hE env hc
    have hdom n φ m := (ReadsPi.real hE n φ m).2
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      evalArgumentsWithPowers, DefinedArgumentsWithPowers, hdom, pow_defined_iff_real, realWithHeads_pow, -eventually_and] at hc ⊢
    norm_num [-eventually_and, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      Real.rpow_neg_one, intValue?_eq_some_iff, sub_eq_add_neg] at hc ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ⊢
    obtain ⟨hf,hA,hD⟩ := hc
    have hD : 0 < c + -d := by linarith
    have hD0 := (Real.sqrt_pos.2 hD).ne'
    obtain ⟨t, h⟩ := elliptic_pi_path_near_zero (2⁻¹ * (e + Real.pi * 2⁻¹)) (2⁻¹ * f) (-(2 * b * (a + -b)⁻¹)) (-(2 * d * (c + -d)⁻¹))
      (mul_ne_zero (inv_ne_zero (by norm_num)) hf)
    refine ⟨t, h.mono fun v hv => ?_⟩
    have hp : RealEllipticPiDomain (-(2 * b * (a + -b)⁻¹)) (2⁻¹ * (e + Real.pi * 2⁻¹ + f * v)) (-(2 * d * (c + -d)⁻¹)) := by
      convert hv using 2; ring
    have hW := sine_pi_half_angle_factor false (u := e+f*v) hA
    have hS := sine_pi_half_angle_factor false (u := e+f*v) hD.ne'
    simp only [Bool.false_eq_true, ite_true, ite_false] at hW hS
    rw [show 2⁻¹ * (e+f*v+Real.pi * 2⁻¹) = 2⁻¹ * (e + Real.pi * 2⁻¹ + f * v) by ring] at hW hS
    have hh := written_pi_source_factors hA hD hp (by simpa only [neg_mul] using hW) (by simpa only [neg_mul] using hS)
    exact ⟨⟨hh.1, .inl hh.2⟩, ⟨⟨by linarith, .inl ⟨⟨hf,hA⟩,hD0⟩⟩,
      ⟨.inl hA, .inl hD.ne'⟩, by convert hp using 2 <;> ring⟩⟩
  · intro E hE env hc t ht
    have hdom n φ m := (ReadsPi.real hE n φ m).2
    have hval n φ m := (ReadsPi.real hE n φ m).1
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, hdom, hval, realWithHeads_pow] at hc ht ⊢
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Real.rpow_neg_one, intValue?_eq_some_iff] at hc ht ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ht ⊢
    obtain ⟨hf,hA,hD⟩ := hc
    have hD : 0 < c + -d := by linarith
    have hD0 := (Real.sqrt_pos.2 hD).ne'
    have hp : RealEllipticPiDomain (-(2 * b * (a + -b)⁻¹)) (2⁻¹ * (e + Real.pi * 2⁻¹) + (2⁻¹ * f) * t) (-(2 * d * (c + -d)⁻¹)) := by
      convert ht.2.2 using 2; ring
    have hW := sine_pi_half_angle_factor false (u := e+f*t) hA
    have hS := sine_pi_half_angle_factor false (u := e+f*t) hD.ne'
    simp only [Bool.false_eq_true, ite_true, ite_false] at hW hS
    rw [show 2⁻¹ * (e+f*t+Real.pi * 2⁻¹) = 2⁻¹ * (e + Real.pi * 2⁻¹) + (2⁻¹ * f) * t by ring] at hW hS
    have hh := hasDerivAt_realEllipticPi_scaled_affine (mul_ne_zero (inv_ne_zero (by norm_num)) hf) hA hD hp
      (by simpa only [neg_mul] using hW) (by simpa only [neg_mul] using hS)
    convert hh using 1
    all_goals try exact (mul_inv_rev _ _).symm
    funext x
    have hcoef : 2 * ((√(c + -d))⁻¹ * ((a + -b)⁻¹ * f⁻¹)) = (2⁻¹ * f * (a + -b) * √(c + -d))⁻¹ := by
      field_simp [hf,hA,hD0]
    rw [hcoef]
    congr 2; norm_num; ring

/-- The written chart can extend past the old opposite-endpoint selector. -/
theorem rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath_instance_real :
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "b" then 1 else if s = "c" then 3/2
      else if s = "d" then 2 else if s = "e" then (Real.pi/2) else if s = "f" then 1 else 0
    (∀ c ∈ rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.body := by
  norm_num [rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule073OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, Real.sin_pi_div_two, Real.sqrt_eq_zero', intValue?_two_real]

/-- The written chart can extend past the old opposite-endpoint selector. -/
theorem rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath_instance_real :
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "b" then 1 else if s = "c" then 3/2
      else if s = "d" then -2 else if s = "e" then -(Real.pi/2) else if s = "f" then 1 else 0
    (∀ c ∈ rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath.body := by
  norm_num [rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormOnWrittenPiPath, rubi04_01_02_01Rule074OneOverProductOfLinearInSinAndSqrtOfLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, Real.sin_pi_div_two, Real.sqrt_eq_zero', intValue?_two_real]

end OSR.Rubi
