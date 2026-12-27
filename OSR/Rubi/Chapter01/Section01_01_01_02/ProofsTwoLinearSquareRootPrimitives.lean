module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearRootArccosh
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Primitives involving two square roots of linear forms. -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_real :
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.conditions
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.result
  have L := InterpretationLaws.real
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have rootTwo (u : ℝ) : FieldInterpretation.real.root u 2 = √u := real_root_two u
  have rootTwoDefined (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have ar (u : ℝ) : FieldInterpretation.real.fn .arccosh u = Real.arcosh u := rfl
  have ad (u : ℝ) : FieldInterpretation.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, one_mul, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ha, ⟨_, hq⟩, b0, _, _⟩ := hc
  let q := d * b⁻¹
  have q0 : 0 < q := hq
  have bq : b * q = d := by dsimp only [q]; field_simp
  have C : c = -(q * a) := by
    apply (mul_left_cancel₀ b0)
    rw [mul_neg, ← mul_assoc, bq]
    linear_combination he
  have V (v : ℝ) : c + d * v = q * (b * v - a) := by
    rw [C, ← bq]; ring
  have hF' : ∀ᶠ v in 𝓝 t, a < b * v := hF.mono fun v h => by
    have v0 := right_ne_zero_of_mul h.2
    have vp := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm v0))
    rw [V] at vp
    exact sub_pos.1 (pos_of_mul_pos_right vp q0.le)
  have ht : a < b * t := hF'.self_of_nhds
  have hy (v : ℝ) (hv : a < b * v) : 1 < b * v * a⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ ha, one_mul]; exact hv
  have du : HasDerivAt (fun v => b * v * a⁻¹) (b * a⁻¹) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).mul_const a⁻¹
  have D := ((Real.hasDerivAt_arcosh (hy t ht)).comp t du).mul_const (b * √q)⁻¹
  refine ⟨_, _, D, ?_, ?_⟩
  · have bt0 : 0 < b * t - a := sub_pos.2 ht
    have at0 : 0 < a + b * t := add_pos ha (ha.trans ht)
    have hh : (b * t * a⁻¹) ^ 2 - 1 = (a + b * t) * (b * t - a) / a ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hh, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, V, Real.sqrt_mul q0.le]
    have u0 : √(a + b * t) ≠ 0 := by positivity
    have v0 : √(b * t - a) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have q1 : √q ≠ 0 := Real.sqrt_ne_zero'.2 q0
    field_simp [u0, v0, q1, b0, ha.ne']
  · filter_upwards [hF'] with v hv
    refine ⟨?_, rfl⟩
    repeat' apply And.intro
    all_goals first | assumption | exact (hy v hv).le |
      exact mul_ne_zero b0 (Real.sqrt_ne_zero'.2 q0) | exact q0.le | exact ha.ne'

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_complex :
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.conditions
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.result
  have L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have rootTwo (u : ℂ) : FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u := rfl
  have rootTwoDefined (u : ℂ) : FieldInterpretation.complex.rootDefined u 2 ↔ u ∈ Complex.slitPlane ∨ u = 0 := and_iff_right intValue_complex_two
  have ar (u : ℂ) : FieldInterpretation.complex.fn .arccosh u = ComplexFunctions.arccosh u := rfl
  have ad (u : ℂ) : FieldInterpretation.complex.fnDefined .arccosh u ↔ u - 1 ∈ Complex.slitPlane := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, complex_lt_iff, Complex.zero_im, Complex.zero_re, one_mul, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨aim, arp⟩, ⟨_, qim, qrp⟩, b0, _, _⟩ := hc
  have ea : (a.re : ℂ) = a := by apply Complex.ext <;> simp [aim]
  let q := (d * b⁻¹).re
  have eq : (q : ℂ) = d * b⁻¹ := by apply Complex.ext <;> simp [q, qim]
  have hq : 0 < q := qrp
  have bq : (q : ℂ) * b = d := by rw [eq, mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have C : c = -(q * a) := by
    apply (mul_left_cancel₀ b0)
    rw [mul_neg, ← mul_assoc, mul_comm b (q : ℂ), bq]
    linear_combination he
  have V (v : ℂ) : c + d * v = (q : ℂ) * (b * v - a) := by rw [C, ← bq]; ring
  have hF' : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane := hF.mono fun v h => by
    refine ⟨h.1.1.resolve_right ?_, h.1.2.resolve_right ?_⟩
    · rw [← complex_sqrt_eq_zero]
      exact left_ne_zero_of_mul h.2
    · rw [← complex_sqrt_eq_zero]
      exact right_ne_zero_of_mul h.2
  have H (v : ℂ) (hv : a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane) :=
    linear_root_arccosh_slopes arp hq b0 (show (a.re : ℂ) + b * v ∈ Complex.slitPlane by simpa only [ea] using hv.1)
      (show (q : ℂ) * (b * v - (a.re : ℂ)) ∈ Complex.slitPlane by simpa only [ea, ← V] using hv.2)
  have ht := (H t hF'.self_of_nhds).2
  dsimp only at ht
  rw [ea, ← V, eq] at ht
  refine ⟨_, _, ht, rfl, ?_⟩
  filter_upwards [hF'] with v hv
  have zc := (H v hv).1
  rw [ea] at zc
  have sq0 : ComplexFunctions.sqrt (q : ℂ) ≠ 0 := by simp only [ne_eq, complex_sqrt_eq_zero]; exact_mod_cast hq.ne'
  refine ⟨?_, rfl⟩
  repeat' apply And.intro
  all_goals first | exact zc | exact eq ▸ Or.inl (Complex.ofReal_mem_slitPlane.2 hq) |
    exact mul_ne_zero b0 (eq ▸ sq0) | exact b0 | (rw [← ea]; exact_mod_cast arp.ne')

end OSR.Rubi
