module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules014To015
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem trig_ratio_rpow {a b c s f k m σ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : f ≠ 0) (hk : k ≠ 0) (hσ : σ * σ = 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hU : 0 < a*s) (hV : 0 < b*c) :
    let U := a*s
    let V := b*c
    let Y := U ^ k⁻¹ * (V ^ k⁻¹)⁻¹
    let D := a^2 + b^2 * Y ^ (2*k)
    let dy := k⁻¹ * U ^ (k⁻¹ + -1) * (a * (σ*c*f)) * (V ^ k⁻¹)⁻¹ +
      U ^ k⁻¹ * (-1 * (V ^ k⁻¹) ^ (-2 : ℤ) * (k⁻¹ * V ^ (k⁻¹ + -1) * (b * ((-σ*s)*f))))
    D ≠ 0 ∧ dy ≠ 0 ∧ σ*k*a*b*f⁻¹ * (Y ^ (k*(m+1)+ -1) * D⁻¹ * dy) = U^m * V^(-m) := by
  intro U V Y D dy
  have hu : U ≠ 0 := hU.ne'
  have hv : V ≠ 0 := hV.ne'
  have hc : c ≠ 0 := right_ne_zero_of_mul hv
  have hs : s ≠ 0 := right_ne_zero_of_mul hu
  have hY : 0 < Y := mul_pos (Real.rpow_pos_of_pos hU _) (inv_pos.2 (Real.rpow_pos_of_pos hV _))
  have hYeq : Y = (U * V⁻¹) ^ k⁻¹ := by
    dsimp [Y]
    rw [Real.mul_rpow hU.le (inv_nonneg.2 hV.le), Real.inv_rpow hV.le]
  have hUV : 0 < U * V⁻¹ := mul_pos hU (inv_pos.2 hV)
  have hD : D = a^2 * b^2 * (V^2)⁻¹ := by
    dsimp [D]
    rw [hYeq, ← Real.rpow_mul hUV.le, show k⁻¹ * (2*k) = 2 by field_simp,
      Real.rpow_two, mul_pow, inv_pow]
    dsimp [U, V]
    field_simp [hc, hb]
    simpa [add_comm] using hsc
  have hdy : dy = (σ*f*a*b*k⁻¹) * Y * (U*V)⁻¹ := by
    dsimp [dy]
    rw [Real.rpow_add hU, Real.rpow_add hV, Real.rpow_neg_one, Real.rpow_neg_one, zpow_neg, zpow_ofNat]
    have hq := (Real.rpow_pos_of_pos hV k⁻¹).ne'
    dsimp [Y, U, V] at hq ⊢
    generalize (a*s) ^ k⁻¹ = A, (b*c) ^ k⁻¹ = B at hq ⊢
    field_simp [ha, hb, hc, hs, hq, hk]
    linear_combination A * σ * hsc
  refine ⟨by rw [hD]; positivity, ?_, ?_⟩
  · rw [hdy]
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hf) ha) hb)
      (inv_ne_zero hk)) hY.ne') (inv_ne_zero (mul_ne_zero hu hv))
  · rw [hdy, hD]
    have he : Y ^ (k*(m+1)+ -1) * Y = (U*V⁻¹) ^ (m+1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY, show k*(m+1)+ -1 + 1 = k*(m+1) by ring,
        hYeq, ← Real.rpow_mul hUV.le, show k⁻¹ * (k * (m+1)) = m+1 by field_simp]
    rw [show V ^ (-m) = (V⁻¹)^m by rw [Real.inv_rpow hV.le, Real.rpow_neg hV.le],
      ← Real.mul_rpow hU.le (inv_nonneg.2 hV.le)]
    calc
      σ*k*a*b*f⁻¹ * (Y ^ (k*(m+1)+ -1) * (a^2*b^2*(V^2)⁻¹)⁻¹ *
          (σ*f*a*b*k⁻¹ * Y * (U*V)⁻¹)) = (Y ^ (k*(m+1)+ -1) * Y) * (V*U⁻¹) := by
            field_simp
            have hσ2 : σ ^ 2 = 1 := by simpa [pow_two] using hσ
            ring_nf
            rw [hσ2]
      _ = (U*V⁻¹)^m := by
        rw [he, Real.rpow_add hUV, Real.rpow_one]
        field_simp

/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `k(m)=2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution.heads rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution.heads, Heads.denominator], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  obtain ⟨hn, hm0, hm1, ⟨hkd, hk⟩, _, ha, hf, hb, _⟩ := hc
  have hm0 : 0 < m := hm0
  have hm1 : m < 1 := hm1
  have hm (j : ℤ) : m ≠ j := fun h => by
    have hj0 : 0 < j := by exact_mod_cast (h ▸ hm0 : (0 : ℝ) < (j : ℝ))
    have hj1 : j < 1 := by exact_mod_cast (h ▸ hm1 : (j : ℝ) < 1)
    omega
  have hn : n = -m := by linarith
  refine ⟨k * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, one_mul, hkd, hk, hf, not_false_eq_true, true_and, and_true] at hx ⊢
  simp only [show (FieldInterpretation.real.withHeadInterpretation E).sin = Real.sin from rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).cos = Real.cos from rfl] at hx ⊢
  change (0 < a * Real.sin (e+f*x) ∨ _) ∧ (0 < b * Real.cos (e+f*x) ∨ _) at hx
  have hU := hx.1.resolve_right fun ⟨_, j, h⟩ => hm j h
  have hV := hx.2.resolve_right fun ⟨_, j, h⟩ => hm (-j) (by push_cast; linarith [h, hn])
  have hY := mul_pos (Real.rpow_pos_of_pos hU k⁻¹) (inv_pos.2 (Real.rpow_pos_of_pos hV k⁻¹))
  have H := trig_ratio_rpow (m := m) (k := k) (σ := 1) ha hb hf hk (by norm_num) (by nlinarith [Real.sin_sq_add_cos_sq (e+f*x)]) hU hV
  refine ⟨⟨.inl hU, .inl hV, (Real.rpow_pos_of_pos hV _).ne'⟩, ⟨.inl hY, .inl hY, H.1⟩, ?_, ?_⟩
  · rw [hn]
    simpa only [one_mul, neg_one_mul, neg_mul] using H.2.2
  · simpa only [one_mul, neg_one_mul, neg_mul] using H.2.1


/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `k(m)=2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution.heads rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution.heads, Heads.denominator], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  slope_values [rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  obtain ⟨hn, hm0, hm1, ⟨hkd, hk⟩, _, ha, hf, hb, _⟩ := hc
  have hm0 : 0 < m := hm0
  have hm1 : m < 1 := hm1
  have hm (j : ℤ) : m ≠ j := fun h => by
    have hj0 : 0 < j := by exact_mod_cast (h ▸ hm0 : (0 : ℝ) < (j : ℝ))
    have hj1 : j < 1 := by exact_mod_cast (h ▸ hm1 : (j : ℝ) < 1)
    omega
  have hn : n = -m := by linarith
  refine ⟨-1 * k * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, one_mul, hkd, hk, hf, not_false_eq_true, true_and, and_true] at hx ⊢
  simp only [show (FieldInterpretation.real.withHeadInterpretation E).sin = Real.sin from rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).cos = Real.cos from rfl] at hx ⊢
  change (0 < a * Real.cos (e+f*x) ∨ _) ∧ (0 < b * Real.sin (e+f*x) ∨ _) at hx
  have hU := hx.1.resolve_right fun ⟨_, j, h⟩ => hm j h
  have hV := hx.2.resolve_right fun ⟨_, j, h⟩ => hm (-j) (by push_cast; linarith [h, hn])
  have hY := mul_pos (Real.rpow_pos_of_pos hU k⁻¹) (inv_pos.2 (Real.rpow_pos_of_pos hV k⁻¹))
  have H := trig_ratio_rpow (m := m) (k := k) (σ := -1) ha hb hf hk (by norm_num) (by nlinarith [Real.sin_sq_add_cos_sq (e+f*x)]) hU hV
  refine ⟨⟨.inl hU, .inl hV, (Real.rpow_pos_of_pos hV _).ne'⟩, ⟨.inl hY, .inl hY, H.1⟩, ?_, ?_⟩
  · rw [hn]
    simpa only [neg_one_mul, neg_neg, neg_mul, one_mul] using H.2.2
  · simpa only [neg_one_mul, neg_neg, neg_mul, one_mul] using H.2.1


/-- Build the logarithmic-ratio substitution for the sine/cosine pair. -/
def logRatioSubstitution (R : CalculusRule) (first second : UnaryOperation) (sgn : ℤ) : CalculusRule :=
  let θ := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
  let A := .app2 .mul (.var "a") (.app1 first θ)
  let B := .app2 .mul (.var "b") (.app1 second θ)
  let Y := .app2 .add (.app1 .ln A) (.app2 .mul (.int (-1)) (.app1 .ln B))
  let H := .app2 .mul (.app1 .exp (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "x")))
    (.pow (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.pow (.var "b") (.int 2)) (.app1 .exp (.app2 .mul (.int 2) (.var "x"))))) (.int (-1)))
  let K := .app2 .mul (.app2 .mul (.app2 .mul (.int sgn) (.var "a")) (.var "b")) (.pow (.var "f") (.int (-1)))
  { R with
    id := R.id ++ "LogarithmicRatioForm"
    conditions := R.conditions.take 3 ++ R.conditions.drop 5
    result := .app2 .mul K (.var "I1")
    integrals := [("I1", H)]
    substs := [("I1", Y)]
    description := "Complex substitution using the difference of the two principal logarithms" }

private theorem complex_log_ratio_identity {a b s c f m σ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : f ≠ 0) (hσ : σ * σ = 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hU : a * s ∈ Complex.slitPlane) (hV : b * c ∈ Complex.slitPlane) :
    let U := a*s
    let V := b*c
    let Y := Complex.log U + -1 * Complex.log V
    let D := a^2 + b^2 * Complex.exp (2*Y)
    let dy := U⁻¹ * (a * (σ*c*f)) + -1 * (V⁻¹ * (b * ((-σ*s)*f)))
    D ≠ 0 ∧ dy ≠ 0 ∧ σ*a*b*f⁻¹ * (Complex.exp ((m+1)*Y) * D⁻¹ * dy) = (U:ℂ)^m * V^(-m) := by
  intro U V Y D dy
  have hu : U ≠ 0 := Complex.slitPlane_ne_zero hU
  have hv : V ≠ 0 := Complex.slitPlane_ne_zero hV
  have hs : s ≠ 0 := right_ne_zero_of_mul hu
  have hc : c ≠ 0 := right_ne_zero_of_mul hv
  have hY : Complex.exp Y = U*V⁻¹ := by
    simp only [Y, neg_one_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_log hu, Complex.exp_log hv]
  have hD : D = a^2 * b^2 * (V^2)⁻¹ := by
    dsimp [D]
    rw [two_mul, Complex.exp_add, hY]
    dsimp [U, V]
    field_simp [hb, hc]
    simpa [add_comm] using hsc
  have hdy : dy = σ * f * a * b * (U*V)⁻¹ := by
    dsimp [dy, U, V]
    field_simp [ha, hb, hs, hc]
    linear_combination σ * hsc
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  refine ⟨by rw [hD]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) (inv_ne_zero (pow_ne_zero 2 hv)),
    by rw [hdy]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hf) ha) hb) (inv_ne_zero (mul_ne_zero hu hv)), ?_⟩
  rw [hdy, hD, Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hv, ← Complex.exp_add]
  have hE : Complex.exp ((m+1)*Y) = Complex.exp (Complex.log U * m + Complex.log V * (-m)) * (U*V⁻¹) := by
    rw [← hY, ← Complex.exp_add]
    congr 1
    dsimp [Y]
    ring
  rw [hE]
  generalize Complex.exp (Complex.log U * m + Complex.log V * (-m)) = W
  field_simp
  have hσ2 : σ ^ 2 = 1 := by simpa [pow_two] using hσ
  ring_nf
  rw [hσ2, one_mul]

/-- Use the difference of the logarithms, not the principal logarithm of their quotient. -/
def rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitutionLogarithmicRatioForm : CalculusRule :=
  logRatioSubstitution rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution .sin .cos 1

/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitutionLogarithmicRatioForm_holds_complex :
    rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitutionLogarithmicRatioForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_complex (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitutionLogarithmicRatioForm, logRatioSubstitution, rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append] at hc h0 ⊢
  slope_values [rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨hmn, hm0, hm1, ha, hf, hb, _⟩ := hc
  have hm (j : ℤ) : m ≠ j := by
    intro hj
    have h0 : (0 : ℝ) < (j : ℝ) := by
      have h := hm0.2.2
      simpa [hj] using h
    have h1 : (j : ℝ) < 1 := by
      have h := hm1.2.2
      simpa [hj] using h
    have j0 : 0 < j := by exact_mod_cast h0
    have j1 : j < 1 := by exact_mod_cast h1
    omega
  have hn : n = -m := eq_neg_of_add_eq_zero_right hmn
  subst n
  refine ⟨(1 : ℂ) * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [hf, not_false_eq_true, true_and, and_true]
  let U := a * Complex.sin (e + f * x)
  let V := b * Complex.cos (e + f * x)
  have hU : U ∈ Complex.slitPlane := hx.1.resolve_right fun ⟨_, j, hj⟩ =>
    hm j hj
  have hV : V ∈ Complex.slitPlane := hx.2.resolve_right fun ⟨_, j, hj⟩ =>
    hm (-j) (by push_cast; rw [← hj, neg_neg])
  have hu := Complex.slitPlane_ne_zero hU
  have hv := Complex.slitPlane_ne_zero hV
  have du : FunctionHasDerivativeAt FieldInterpretation.complex .ln U :=
    ⟨Complex.hasDerivAt_log hU, Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hU) fun _ => Complex.slitPlane_ne_zero⟩
  have dv : FunctionHasDerivativeAt FieldInterpretation.complex .ln V :=
    ⟨Complex.hasDerivAt_log hV, Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hV) fun _ => Complex.slitPlane_ne_zero⟩
  have hid := complex_log_ratio_identity (m := m) (σ := (1 : ℂ)) ha hb hf (by norm_num)
    (by linear_combination Complex.sin_sq_add_cos_sq (e + f * x)) hU hV
  simp only [show FieldInterpretation.complex.sin = Complex.sin from rfl,
    show FieldInterpretation.complex.cos = Complex.cos from rfl,
    show FieldInterpretation.complex.ln = Complex.log from rfl,
    show FieldInterpretation.complex.exp = Complex.exp from rfl,
    show ∀ u v : ℂ, PowerExtension.complex.pow u v = u ^ v from fun _ _ => rfl,
    one_mul, neg_one_mul, neg_mul, neg_neg] at hid ⊢
  repeat' apply And.intro
  all_goals first
    | exact hu
    | exact hv
    | exact du.1
    | exact du.2
    | exact dv.1
    | exact dv.2
    | exact hid.1
    | exact hid.2.2
    | exact hid.2.1


/-- Use the difference of the logarithms, not the principal logarithm of their quotient. -/
def rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitutionLogarithmicRatioForm : CalculusRule :=
  logRatioSubstitution rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution .cos .sin (-1)

/-- Instance: `a=b=f=1`, `m=1/2`, `n=-1/2`, `e=π/4`, and `x=0`. -/
theorem rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitutionLogarithmicRatioForm_holds_complex :
    rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitutionLogarithmicRatioForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let L := InterpretationLaws.complex
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_complex (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitutionLogarithmicRatioForm, logRatioSubstitution, rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append] at hc h0 ⊢
  slope_values [rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨hmn, hm0, hm1, ha, hf, hb, _⟩ := hc
  have hm (j : ℤ) : m ≠ j := by
    intro hj
    have h0 : (0 : ℝ) < (j : ℝ) := by
      have h := hm0.2.2
      simpa [hj] using h
    have h1 : (j : ℝ) < 1 := by
      have h := hm1.2.2
      simpa [hj] using h
    have j0 : 0 < j := by exact_mod_cast h0
    have j1 : j < 1 := by exact_mod_cast h1
    omega
  have hn : n = -m := eq_neg_of_add_eq_zero_right hmn
  subst n
  refine ⟨(-1 : ℂ) * a * b * f⁻¹, .of_forall fun x hx => ?_⟩
  simp only [hf, not_false_eq_true, true_and, and_true]
  let U := a * Complex.cos (e + f * x)
  let V := b * Complex.sin (e + f * x)
  have hU : U ∈ Complex.slitPlane := hx.1.resolve_right fun ⟨_, j, hj⟩ =>
    hm j hj
  have hV : V ∈ Complex.slitPlane := hx.2.resolve_right fun ⟨_, j, hj⟩ =>
    hm (-j) (by push_cast; rw [← hj, neg_neg])
  have hu := Complex.slitPlane_ne_zero hU
  have hv := Complex.slitPlane_ne_zero hV
  have du : FunctionHasDerivativeAt FieldInterpretation.complex .ln U :=
    ⟨Complex.hasDerivAt_log hU, Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hU) fun _ => Complex.slitPlane_ne_zero⟩
  have dv : FunctionHasDerivativeAt FieldInterpretation.complex .ln V :=
    ⟨Complex.hasDerivAt_log hV, Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hV) fun _ => Complex.slitPlane_ne_zero⟩
  have hid := complex_log_ratio_identity (m := m) (σ := (-1 : ℂ)) ha hb hf (by norm_num)
    (by linear_combination Complex.sin_sq_add_cos_sq (e + f * x)) hU hV
  simp only [show FieldInterpretation.complex.sin = Complex.sin from rfl,
    show FieldInterpretation.complex.cos = Complex.cos from rfl,
    show FieldInterpretation.complex.ln = Complex.log from rfl,
    show FieldInterpretation.complex.exp = Complex.exp from rfl,
    show ∀ u v : ℂ, PowerExtension.complex.pow u v = u ^ v from fun _ _ => rfl,
    one_mul, neg_one_mul, neg_mul, neg_neg] at hid ⊢
  repeat' apply And.intro
  all_goals first
    | exact hu
    | exact hv
    | exact du.1
    | exact du.2
    | exact dv.1
    | exact dv.2
    | exact hid.1
    | exact hid.2.2
    | exact hid.2.1


end OSR.Rubi
