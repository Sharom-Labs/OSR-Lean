module

public import OSR.Rubi.C4.S4_7_5.StatedInverseAngles
public import OSR.Toolkit.InverseAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap
public import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.7.5: substitutions with an inverse trigonometric function of the new variable -/

namespace OSR.Rubi.S4_7_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule1_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule1_nonzero_cosine.conditions rule1_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule1_nonzero_cosine.conditions rule1_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      AntiderivSubstHoldsF I P "x" rule1_nonzero_cosine.conditions F' rule1_nonzero_cosine.result rule1_nonzero_cosine.integrals rule1_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule1_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule1_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).1
    have en : I.sin ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).1
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rule1_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule1_nonzero_cosine.conditions rule1_nonzero_cosine.body rule1_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule1_nonzero_cosine] at hc' hF
  simp only [rule1_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule1_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rule1_nonzero_cosine]⟩

theorem rule1_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule1_nonzero_cosine.heads rule1_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule1_nonzero_cosine_substF).1 (by simp [Supported, rule1_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule1_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule1_nonzero_cosine.heads rule1_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule1_nonzero_cosine_substF).2 (by simp [Supported, rule1_nonzero_cosine.heads]) rule1_nonzero_cosine_cut

theorem rule2_nonzero_sine_and_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule2_nonzero_sine_and_cosine.conditions rule2_nonzero_sine_and_cosine.body F' [((.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule2_nonzero_sine_and_cosine.conditions rule2_nonzero_sine_and_cosine.body [(.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      AntiderivSubstHoldsF I P "x" rule2_nonzero_sine_and_cosine.conditions F' rule2_nonzero_sine_and_cosine.result rule2_nonzero_sine_and_cosine.integrals rule2_nonzero_sine_and_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule2_nonzero_sine_and_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule2_nonzero_sine_and_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hCS := L.pow.ne_zero _ _ hz
    have hC : I.cos (c + d * x) ≠ 0 := left_ne_zero_of_mul hCS
    have hS : I.sin (c + d * x) ≠ 0 := right_ne_zero_of_mul hCS
    have hct : (I.fn .cot (c + d * x))⁻¹ = I.tan (c + d * x) := by rw [L.fn.cot_eq, L.fn.tan_eq, mul_inv, inv_inv, mul_comm]
    have hc0 : I.fn .cot (c + d * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero hC (inv_ne_zero hS)
    have hs2 : 1 + I.fn .cot (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.cot_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0 hS
      generalize I.cos (c + d * x) = C at h q0
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    rw [hct]
    have hA := AT.defined _ hC hz2
    have em : I.cos ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).2
    have en : I.cos ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).2
    rw [em, en]
    refine ⟨⟨L.fn.cot_of _ hS, FnDeriv.cot L.fn (L.fn.cot_of _ hS) rfl⟩, ⟨⟨⟨⟨hc0, hA⟩, hc0, hA⟩, hF⟩, hs2⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl ?_)⟩
    · generalize I.fn .cot (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.fn .cot (c + d * x) = T at *
      field_simp at h
      grind

theorem rule2_nonzero_sine_and_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule2_nonzero_sine_and_cosine.conditions rule2_nonzero_sine_and_cosine.body rule2_nonzero_sine_and_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule2_nonzero_sine_and_cosine] at hc' hF
  simp only [rule2_nonzero_sine_and_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule2_nonzero_sine_and_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rule2_nonzero_sine_and_cosine]⟩

theorem rule2_nonzero_sine_and_cosine_v2fractional_real : CRule.HoldsFX rule2_nonzero_sine_and_cosine.heads rule2_nonzero_sine_and_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rule2_nonzero_sine_and_cosine_substF).1 (by simp [Supported, rule2_nonzero_sine_and_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule2_nonzero_sine_and_cosine_v2fractional_complex : CRule.HoldsFX rule2_nonzero_sine_and_cosine.heads rule2_nonzero_sine_and_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rule2_nonzero_sine_and_cosine_substF).2 (by simp [Supported, rule2_nonzero_sine_and_cosine.heads]) rule2_nonzero_sine_and_cosine_cut

theorem rule3_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule3_nonzero_cosine.conditions rule3_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule3_nonzero_cosine.conditions rule3_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      AntiderivSubstHoldsF I P "x" rule3_nonzero_cosine.conditions F' rule3_nonzero_cosine.result rule3_nonzero_cosine.integrals rule3_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule3_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule3_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
    obtain ⟨jp, hjp⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
    obtain rfl : p = ((2 * jp : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    obtain ⟨σ, hσ, hj⟩ := AT.odd _ hC
    have em : I.sin ((2 * (jm : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).1
    have en : I.sin ((2 * (jn : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.sin ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).1
    rw [em, en]
    have n1 := L.pow.ne_zero _ _ hF
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
    rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
    have q1 := L.int_pow (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) n1 rfl rfl
    have q2 := L.int_pow (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) (mul_ne_zero hσ0 n1) rfl rfl
    have h5 : σ ^ (2 * jp) = 1 := by rw [zpow_mul, zpow_ofNat, hσ, one_zpow]
    rw [q1.2, q2.2, mul_zpow, h5]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, q2.1⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rule3_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule3_nonzero_cosine.conditions rule3_nonzero_cosine.body rule3_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule3_nonzero_cosine] at hc' hF
  simp only [rule3_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule3_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rule3_nonzero_cosine]⟩

theorem rule3_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule3_nonzero_cosine.heads rule3_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule3_nonzero_cosine_substF).1 (by simp [Supported, rule3_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule3_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule3_nonzero_cosine.heads rule3_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule3_nonzero_cosine_substF).2 (by simp [Supported, rule3_nonzero_cosine.heads]) rule3_nonzero_cosine_cut

theorem rule4_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule4_nonzero_cosine.conditions rule4_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule4_nonzero_cosine.conditions rule4_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      AntiderivSubstHoldsF I P "x" rule4_nonzero_cosine.conditions F' rule4_nonzero_cosine.result rule4_nonzero_cosine.integrals rule4_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule4_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule4_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
    obtain ⟨jp, hjp⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
    obtain rfl : p = ((2 * jp : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    obtain ⟨σ, hσ, hj⟩ := AT.odd _ hC
    have em : I.cos ((2 * (jm : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
    have en : I.cos ((2 * (jn : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
    rw [em, en]
    have n1 := L.pow.ne_zero _ _ hF
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
    rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
    have q1 := L.int_pow (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) n1 rfl rfl
    have q2 := L.int_pow (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) (mul_ne_zero hσ0 n1) rfl rfl
    have h5 : σ ^ (2 * jp) = 1 := by rw [zpow_mul, zpow_ofNat, hσ, one_zpow]
    rw [q1.2, q2.2, mul_zpow, h5]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, q2.1⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rule4_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule4_nonzero_cosine.conditions rule4_nonzero_cosine.body rule4_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule4_nonzero_cosine] at hc' hF
  simp only [rule4_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule4_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rule4_nonzero_cosine]⟩

theorem rule4_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule4_nonzero_cosine.heads rule4_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule4_nonzero_cosine_substF).1 (by simp [Supported, rule4_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule4_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule4_nonzero_cosine.heads rule4_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule4_nonzero_cosine_substF).2 (by simp [Supported, rule4_nonzero_cosine.heads]) rule4_nonzero_cosine_cut

theorem rule5_nonzero_sine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I)
    (hR : ∀ u, I.sin u ≠ 0 → I.rootDefined (1 - I.cos u ^ 2) 2) {F' : Expr}
    (hB : Bases I P rule5_nonzero_sine.conditions rule5_nonzero_sine.body F' [((.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    AntiderivSubstHoldsF I P "x" rule5_nonzero_sine.conditions F' rule5_nonzero_sine.result rule5_nonzero_sine.integrals rule5_nonzero_sine.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule5_nonzero_sine] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.sin u) 0 → I.sin u ≠ 0 ∧ I.rootDefined (1 - I.cos u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.cos (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arccos _ hr hr0
  rw [show 1 + -1 * I.cos (c + d * x) ^ 2 = 1 - I.cos (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((jm : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jm : 𝕜) * (c + d * x)) := hj jm
  have en : I.sin ((jn : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jn : 𝕜) * (c + d * x)) := hj jn
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl (mul_ne_zero (neg_ne_zero.2 hS) hd))⟩
  field_simp

theorem rule5_nonzero_sine_v2fractional_real : CRule.HoldsFX rule5_nonzero_sine.heads rule5_nonzero_sine .real := by
  refine ⟨by simp [Supported, rule5_nonzero_sine.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  change ExcludedIsolatedF _ _ "x" rule5_nonzero_sine.conditions rule5_nonzero_sine.body [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    AntiderivSubstHoldsF _ _ "x" rule5_nonzero_sine.conditions (away rule5_nonzero_sine.body [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rule5_nonzero_sine.result rule5_nonzero_sine.integrals rule5_nonzero_sine.substs
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, rule5_nonzero_sine_substF L openMaps_real (.realWith E) (fun u _ => ?_)
    (L.bases_away _ _ _)⟩
  · slope_values [rule5_nonzero_sine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (Interp.real.withExt E).sin (env "c" + env "d" * x) = S at *
    generalize (Interp.real.withExt E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.cos u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u)]

theorem rule5_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I) {F' : Expr}
    (hB : Bases I P rule5_offCut.conditions rule5_offCut.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    AntiderivSubstHoldsF I P "x" rule5_offCut.conditions F' rule5_offCut.result rule5_offCut.integrals rule5_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule5_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.cos u ^ 2) 2⁻¹ → I.sin u ≠ 0 ∧ I.rootDefined (1 - I.cos u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.cos u ^ 2 = 1 + -1 * I.cos u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.cos (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arccos _ hr hr0
  rw [show 1 + -1 * I.cos (c + d * x) ^ 2 = 1 - I.cos (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((jm : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jm : 𝕜) * (c + d * x)) := hj jm
  have en : I.sin ((jn : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jn : 𝕜) * (c + d * x)) := hj jn
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl (mul_ne_zero (neg_ne_zero.2 hS) hd))⟩
  field_simp

theorem rule5_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5_offCut.conditions rule5_offCut.body rule5_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule5_offCut] at hc' hF
  simp only [rule5_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule5_offCut] at ⊢,
    (((varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rule5_offCut]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rule5_offCut_v2fractional_complex : CRule.HoldsFX rule5_offCut.heads rule5_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5_offCut.heads]) rule5_offCut_cut
    fun E => rule5_offCut_substF (Laws.complexWith E) openMaps_complex (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule5_offCut]))

theorem rule6_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I)
    (hR : ∀ u, I.cos u ≠ 0 → I.rootDefined (1 - I.sin u ^ 2) 2) {F' : Expr}
    (hB : Bases I P rule6_nonzero_cosine.conditions rule6_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    AntiderivSubstHoldsF I P "x" rule6_nonzero_cosine.conditions F' rule6_nonzero_cosine.result rule6_nonzero_cosine.integrals rule6_nonzero_cosine.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule6_nonzero_cosine] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.cos u) 0 → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.cos ((2 * (jm : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rule6_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule6_nonzero_cosine.heads rule6_nonzero_cosine .real := by
  refine ⟨by simp [Supported, rule6_nonzero_cosine.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  change ExcludedIsolatedF _ _ "x" rule6_nonzero_cosine.conditions rule6_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    AntiderivSubstHoldsF _ _ "x" rule6_nonzero_cosine.conditions (away rule6_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rule6_nonzero_cosine.result rule6_nonzero_cosine.integrals rule6_nonzero_cosine.substs
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, rule6_nonzero_cosine_substF L openMaps_real (.realWith E) (fun u _ => ?_)
    (L.bases_away _ _ _)⟩
  · slope_values [rule6_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (Interp.real.withExt E).sin (env "c" + env "d" * x) = S at *
    generalize (Interp.real.withExt E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.sin u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]

theorem rule6_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I) {F' : Expr}
    (hB : Bases I P rule6_offCut.conditions rule6_offCut.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    AntiderivSubstHoldsF I P "x" rule6_offCut.conditions F' rule6_offCut.result rule6_offCut.integrals rule6_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule6_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.sin u ^ 2) 2⁻¹ → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.sin u ^ 2 = 1 + -1 * I.sin u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.cos ((2 * (jm : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rule6_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6_offCut.conditions rule6_offCut.body rule6_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule6_offCut] at hc' hF
  simp only [rule6_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule6_offCut] at ⊢,
    (((varies_sine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rule6_offCut]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rule6_offCut_v2fractional_complex : CRule.HoldsFX rule6_offCut.heads rule6_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6_offCut.heads]) rule6_offCut_cut
    fun E => rule6_offCut_substF (Laws.complexWith E) openMaps_complex (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule6_offCut]))

theorem rule7_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule7_nonzero_cosine.conditions rule7_nonzero_cosine.body F' [((.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule7_nonzero_cosine.conditions rule7_nonzero_cosine.body [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      AntiderivSubstHoldsF I P "x" rule7_nonzero_cosine.conditions F' rule7_nonzero_cosine.result rule7_nonzero_cosine.integrals rule7_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule7_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule7_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).1.trans (congrArg _ (by field_simp))
    have en : I.sin (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).1.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rule7_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule7_nonzero_cosine.conditions rule7_nonzero_cosine.body rule7_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule7_nonzero_cosine] at hc' hF
  simp only [rule7_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule7_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rule7_nonzero_cosine]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rule7_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule7_nonzero_cosine.heads rule7_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule7_nonzero_cosine_substF).1 (by simp [Supported, rule7_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule7_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule7_nonzero_cosine.heads rule7_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule7_nonzero_cosine_substF).2 (by simp [Supported, rule7_nonzero_cosine.heads]) rule7_nonzero_cosine_cut

theorem rule8_nonzero_sine_and_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule8_nonzero_sine_and_cosine.conditions rule8_nonzero_sine_and_cosine.body F' [((.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule8_nonzero_sine_and_cosine.conditions rule8_nonzero_sine_and_cosine.body [(.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))] ∧
      AntiderivSubstHoldsF I P "x" rule8_nonzero_sine_and_cosine.conditions F' rule8_nonzero_sine_and_cosine.result rule8_nonzero_sine_and_cosine.integrals rule8_nonzero_sine_and_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule8_nonzero_sine_and_cosine] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule8_nonzero_sine_and_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hCS := L.pow.ne_zero _ _ hz
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := left_ne_zero_of_mul hCS
    have hS : I.sin (1 * 2⁻¹ * (c + d * x)) ≠ 0 := right_ne_zero_of_mul hCS
    have hct : (I.fn .cot (1 * 2⁻¹ * (c + d * x)))⁻¹ = I.tan (1 * 2⁻¹ * (c + d * x)) := by rw [L.fn.cot_eq, L.fn.tan_eq, mul_inv, inv_inv, mul_comm]
    have hc0 : I.fn .cot (1 * 2⁻¹ * (c + d * x)) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero hC (inv_ne_zero hS)
    have hs2 : 1 + I.fn .cot (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.cot_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0 hS
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    rw [hct]
    have hA := AT.defined _ hC hz2
    have em : I.cos (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).2.trans (congrArg _ (by field_simp))
    have en : I.cos (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).2.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.cot_of _ hS, FnDeriv.cot L.fn (L.fn.cot_of _ hS) rfl⟩, ⟨⟨⟨⟨hc0, hA⟩, hc0, hA⟩, hF⟩, hs2⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl ?_)⟩
    · generalize I.fn .cot (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.fn .cot (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rule8_nonzero_sine_and_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8_nonzero_sine_and_cosine.conditions rule8_nonzero_sine_and_cosine.body rule8_nonzero_sine_and_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule8_nonzero_sine_and_cosine] at hc' hF
  simp only [rule8_nonzero_sine_and_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule8_nonzero_sine_and_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rule8_nonzero_sine_and_cosine]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rule8_nonzero_sine_and_cosine_v2fractional_real : CRule.HoldsFX rule8_nonzero_sine_and_cosine.heads rule8_nonzero_sine_and_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rule8_nonzero_sine_and_cosine_substF).1 (by simp [Supported, rule8_nonzero_sine_and_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule8_nonzero_sine_and_cosine_v2fractional_complex : CRule.HoldsFX rule8_nonzero_sine_and_cosine.heads rule8_nonzero_sine_and_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rule8_nonzero_sine_and_cosine_substF).2 (by simp [Supported, rule8_nonzero_sine_and_cosine.heads]) rule8_nonzero_sine_and_cosine_cut

theorem rule9_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule9_nonzero_cosine.conditions rule9_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule9_nonzero_cosine.conditions rule9_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      AntiderivSubstHoldsF I P "x" rule9_nonzero_cosine.conditions F' rule9_nonzero_cosine.result rule9_nonzero_cosine.integrals rule9_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule9_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule9_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).1
    have en : I.cos ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).2
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rule9_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9_nonzero_cosine.conditions rule9_nonzero_cosine.body rule9_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule9_nonzero_cosine] at hc' hF
  simp only [rule9_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule9_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rule9_nonzero_cosine]⟩

theorem rule9_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule9_nonzero_cosine.heads rule9_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule9_nonzero_cosine_substF).1 (by simp [Supported, rule9_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule9_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule9_nonzero_cosine.heads rule9_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule9_nonzero_cosine_substF).2 (by simp [Supported, rule9_nonzero_cosine.heads]) rule9_nonzero_cosine_cut

theorem rule10_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I)
    (hR : ∀ u, I.cos u ≠ 0 → I.rootDefined (1 - I.sin u ^ 2) 2) {F' : Expr}
    (hB : Bases I P rule10_nonzero_cosine.conditions rule10_nonzero_cosine.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    AntiderivSubstHoldsF I P "x" rule10_nonzero_cosine.conditions F' rule10_nonzero_cosine.result rule10_nonzero_cosine.integrals rule10_nonzero_cosine.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule10_nonzero_cosine] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.cos u) 0 → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((2 * (jm : 𝕜)) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (hj jm).1
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rule10_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule10_nonzero_cosine.heads rule10_nonzero_cosine .real := by
  refine ⟨by simp [Supported, rule10_nonzero_cosine.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  change ExcludedIsolatedF _ _ "x" rule10_nonzero_cosine.conditions rule10_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    AntiderivSubstHoldsF _ _ "x" rule10_nonzero_cosine.conditions (away rule10_nonzero_cosine.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rule10_nonzero_cosine.result rule10_nonzero_cosine.integrals rule10_nonzero_cosine.substs
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, rule10_nonzero_cosine_substF L openMaps_real (.realWith E) (fun u _ => ?_)
    (L.bases_away _ _ _)⟩
  · slope_values [rule10_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (Interp.real.withExt E).sin (env "c" + env "d" * x) = S at *
    generalize (Interp.real.withExt E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.sin u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]

theorem rule10_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AS : ArcsinAngle I) {F' : Expr}
    (hB : Bases I P rule10_offCut.conditions rule10_offCut.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    AntiderivSubstHoldsF I P "x" rule10_offCut.conditions F' rule10_offCut.result rule10_offCut.integrals rule10_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule10_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.sin u ^ 2) 2⁻¹ → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.sin u ^ 2 = 1 + -1 * I.sin u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((2 * (jm : 𝕜)) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (hj jm).1
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.int_pow (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rule10_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10_offCut.conditions rule10_offCut.body rule10_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule10_offCut] at hc' hF
  simp only [rule10_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule10_offCut] at ⊢,
    (((varies_sine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rule10_offCut]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rule10_offCut_v2fractional_complex : CRule.HoldsFX rule10_offCut.heads rule10_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10_offCut.heads]) rule10_offCut_cut
    fun E => rule10_offCut_substF (Laws.complexWith E) openMaps_complex (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule10_offCut]))

theorem rule11_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (AT : ArctanAngle I P) {F' : Expr}
    (hB : Bases I P rule11_nonzero_cosine.conditions rule11_nonzero_cosine.body F' [((.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedIsolatedF I P "x" rule11_nonzero_cosine.conditions rule11_nonzero_cosine.body [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      AntiderivSubstHoldsF I P "x" rule11_nonzero_cosine.conditions F' rule11_nonzero_cosine.result rule11_nonzero_cosine.integrals rule11_nonzero_cosine.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule11_nonzero_cosine] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rule11_nonzero_cosine] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).1.trans (congrArg _ (by field_simp))
    have en : I.cos (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).2.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FnDeriv.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rule11_nonzero_cosine_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule11_nonzero_cosine.conditions rule11_nonzero_cosine.body rule11_nonzero_cosine.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule11_nonzero_cosine] at hc' hF
  simp only [rule11_nonzero_cosine, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule11_nonzero_cosine] at ⊢,
    (varies_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rule11_nonzero_cosine]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rule11_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule11_nonzero_cosine.heads rule11_nonzero_cosine .real :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule11_nonzero_cosine_substF).1 (by simp [Supported, rule11_nonzero_cosine.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rule11_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule11_nonzero_cosine.heads rule11_nonzero_cosine .complex :=
  (holdsFX_excluded_tangent ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rule11_nonzero_cosine_substF).2 (by simp [Supported, rule11_nonzero_cosine.heads]) rule11_nonzero_cosine_cut

end OSR.Rubi.S4_7_5
