module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedHalfRoot
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section

/-!
# Rubi section 1.2.1.2: the substitution of a square root of a linear function
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution.heads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc hF ⊢
  have Z := PowersOfRoots.realWithHeads E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (FieldInterpretation.real.withHeadInterpretation E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, root_of_pow_real E hc h.1⟩
  have hs := L.eventually_hasStrictDerivAt_root_comp hv
  refine ⟨2, fun v => 1 * (2 * (FieldInterpretation.real.withHeadInterpretation E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (FieldInterpretation.real.withHeadInterpretation E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).root v 2) (2 * m + 1) = (PowerExtension.realWithHeads E).pow v m * (FieldInterpretation.real.withHeadInterpretation E).root v 2 := by
    have h1 := (L.alg.add ((FieldInterpretation.real.withHeadInterpretation E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).root v 2) 1 = (FieldInterpretation.real.withHeadInterpretation E).root v 2 := by simpa using L.pow.pow_int ((FieldInterpretation.real.withHeadInterpretation E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.2⟩, ?_⟩
  have x0 := h.2.2
  field_simp

theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution.heads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc hF ⊢
  have Z := PowersOfRoots.complexWithHeads E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (FieldInterpretation.complex.withHeadInterpretation E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, root_of_pow_complex E hc h.1⟩
  have hs := L.eventually_hasStrictDerivAt_root_comp hv
  refine ⟨2, fun v => 1 * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (FieldInterpretation.complex.withHeadInterpretation E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) (2 * m + 1) = (PowerExtension.complexWithHeads E).pow v m * (FieldInterpretation.complex.withHeadInterpretation E).root v 2 := by
    have h1 := (L.alg.add ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) 1 = (FieldInterpretation.complex.withHeadInterpretation E).root v 2 := by simpa using L.pow.pow_int ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.2⟩, ?_⟩
  have x0 := h.2.2
  field_simp

theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution.heads rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.realWithHeads E
  obtain ⟨c1, l1, ⟨sd, D0⟩, hi⟩ := hc
  replace c1 : c < 0 := c1
  replace l1 : 0 < b ^ 2 + -1 * 4 * a * c := l1
  have c0 : c ≠ 0 := ne_of_lt c1
  have l0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := ne_of_gt l1
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExtension.realWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq_some_iff], (mul_pos (mul_pos (by linarith) (inv_pos.2 l1)) (pos_of_rootDefined_real_of_ne_zero h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (FieldInterpretation.real.withHeadInterpretation E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_mul_of_add_eq_one h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := InterpretationLawsNearPoint.complexWithHeads E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      exact ⟨.of_forall fun _ => l0, .inl ((hasNonzeroDerivativeNear_trinomial (a * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (b := b * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (c := c * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (.inr (mul_ne_zero c0 (mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)))) t).congr_near (.of_forall fun v => by ring))⟩
    · try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      refine ⟨.of_forall fun _ => ⟨sd, D0⟩, hasNonzeroDerivativeNear_linear_or_one (α := 2 * c * d * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (β := 2 * c * e * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left (mul_ne_zero two_ne_zero c0)
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 2 * c * d + -1 * b * 0 + -1 * 0 * s = 2 * c * d by ring]
      field_simp
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.complexWithHeads E
  try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
  obtain ⟨c0, l0, -, sd, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.1.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact rootDefined_complex_of_mem_slitPlane E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_mul_of_add_eq_one h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h.1
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution.heads rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.realWithHeads E
  obtain ⟨c1, l1, ⟨sd, D0⟩, hi⟩ := hc
  replace c1 : c < 0 := c1
  replace l1 : 0 < b ^ 2 + -1 * 4 * a * c := l1
  have c0 : c ≠ 0 := ne_of_lt c1
  have l0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := ne_of_gt l1
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExtension.realWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg (by linarith) (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq_some_iff], (mul_pos (mul_pos (by linarith) (inv_pos.2 l1)) (pos_of_rootDefined_real_of_ne_zero h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (FieldInterpretation.real.withHeadInterpretation E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_mul_of_add_eq_one h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := InterpretationLawsNearPoint.complexWithHeads E
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      exact ⟨.of_forall fun _ => l0, .inl ((hasNonzeroDerivativeNear_trinomial (a * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (b := b * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (c := c * (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹)) (.inr (mul_ne_zero c0 (mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)))) t).congr_near (.of_forall fun v => by ring))⟩
    · try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
      obtain ⟨c0, l0, -, sd, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
      refine ⟨.of_forall fun _ => ⟨sd, D0⟩, hasNonzeroDerivativeNear_linear_or_one (α := 2 * c * d * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (β := 2 * c * e * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left (mul_ne_zero two_ne_zero c0)
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show 2 * c * d + -1 * b * 0 + -1 * 0 * s = 2 * c * d by ring]
      field_simp
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.complexWithHeads E
  try rw [show (PowerExtension.complexWithHeads E).pow b 2 = b ^ 2 by simpa using L.pow.pow_int b 2] at hc
  obtain ⟨c0, l0, -, sd, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, l0⟩).2.2.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((a + b * v + c * v ^ 2)) 2 ∧ (a + b * v + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.1.2
  have eR : ∀ v, (2 * c * (d + e * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + b * v + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero l0)
  have ws : ∀ v, (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := fun v => by ring
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact rootDefined_complex_of_mem_slitPlane E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 ∧ 1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹) ≠ 0) ∧ (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2)) 2 = (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) = ((b + s + 2 * c * v) * (2 * s)⁻¹) * (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) := by
      have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = -1 * c * (s ^ 2)⁻¹ := by rw [s2]
      rw [this]; field_simp; linear_combination -s2
    rw [e1] at h1 ⊢
    exact O.root_mul_of_add_eq_one h1 (e1 ▸ mul_ne_zero w0 h2.2) (by ring)
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((b + s + 2 * c * v) * (2 * s)⁻¹)) (u' := fun _ => (2 * c * (2 * s)⁻¹)) (hU.mono fun v h => ⟨(((((hasStrictDerivAt_id v).const_mul (2 * c)).const_add (b + s)).mul_const (2 * s)⁻¹).congr_deriv (by simp)), h.1⟩)
  refine ⟨2 * s * σ * (c * ρ)⁻¹, fun v => (2 * c * (2 * s)⁻¹) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * e * s * (((b + s + 2 * c * v) * (2 * s)⁻¹)) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹ = (2 * c * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    have h8 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero s0)
    linear_combination -h9 + (e * (b + s + 2 * c * v) * (2 * c * d + -1 * b * e + -1 * e * s)⁻¹) * h8
  obtain ⟨hv1, x1, x2⟩ := h.1
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (-1 * c * (a + b * v + c * v ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹) = -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by ring
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  refine ⟨⟨⟨⟨sd, sd, mul_ne_zero two_ne_zero s0⟩, U1⟩, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero (mul_ne_zero two_ne_zero s0))) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨sd, P1⟩, l0, HW2⟩, ⟨X1, ⟨sd, D0⟩, hR⟩, mul_ne_zero (mul_ne_zero c0 rX) (mul_ne_zero ρ0 rP)⟩
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
  · exact ⟨⟨⟨sd, sd, D0⟩, hR⟩, V1, rV⟩
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((b + s + 2 * c * v) * (2 * s)⁻¹)) 2 = rV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + b * v + c * v ^ 2)) 2 = rX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = rP at *
    field_simp
    linear_combination -hUV

theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution.heads rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.realWithHeads E
  obtain ⟨a1, c1, ⟨⟨-, sd⟩, D0⟩, hi⟩ := hc
  replace a1 : 0 < a := a1
  replace c1 : c < 0 := c1
  have a0 := ne_of_gt a1
  have c0 := ne_of_lt c1
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((a + c * v ^ 2)) 2 ∧ (a + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.2
  have eR : ∀ v, (c * (d + e * v) * (c * d + -1 * a * e * s)⁻¹) = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := Pd.mono fun v h => by
    have hj : (∃ k : ℤ, m = k) → (PowerExtension.realWithHeads E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := fun ⟨k, hk⟩ => by rw [hk]; exact L.pow.int_defined _ k (mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) (L.pow.ne_zero _ _ h))
    rcases hi with hi | hi
    · exact hj hi
    · rcases h with h | h
      · exact .inl (mul_pos (mul_pos_of_neg_of_neg c1 (inv_lt_zero.2 (show _ < _ from hi.2))) h)
      · exact hj h.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero c0 (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : a⁻¹ ≠ 0 := inv_ne_zero a0
  have ws : ∀ v, (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := fun v => by field_simp
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a⁻¹ * (a + c * v ^ 2)) 2 := Xd.mono fun v h => ⟨by simp [intValue?_eq_some_iff], (mul_pos (inv_pos.2 a1) (pos_of_rootDefined_real_of_ne_zero h.1 h.2)).le⟩
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.real.withHeadInterpretation E).root (a⁻¹ * (a + c * v ^ 2)) 2 = 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : a⁻¹ * (a + c * v ^ 2) = 4 * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (by simpa using O.lt_nat 4 (by norm_num)) h1 (fun z => mul_ne_zero w0 h2.2 (by rw [e1, z, mul_zero])) (by ring)
    rwa [O.sqrt_four_eq_two] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨2 * a * s * σ * (c * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * a * e * s * (((1 + -1 * s * v) * 2⁻¹)) * (c * d + -1 * a * e * s)⁻¹ = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9 - e * v * (c * d + -1 * a * e * s)⁻¹ * s3
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := by field_simp
  have h := h
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, c0, sd, D0, HW2, h.1, X1, hR, rX, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.real.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExtension.realWithHeads E).pow ((d + e * v)) m = gP at *
    field_simp
    linear_combination -c * hUV + σ * gX * s3

theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals have O := InterpretationLawsNearPoint.complexWithHeads E
    all_goals generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
    · obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
      exact ⟨.of_forall fun _ => a0, .inl ((hasNonzeroDerivativeNear_trinomial 1 (b := 0) (c := c * a⁻¹) (.inr (mul_ne_zero c0 (inv_ne_zero a0))) t).congr_near (.of_forall fun v => by ring))⟩
    · obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
      have s2 := L.root_sq _ sd
      have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
      generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 = s at *
      have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
      refine ⟨.of_forall fun _ => ?_, hasNonzeroDerivativeNear_linear_or_one (α := c * d * (c * d + -1 * a * e * s)⁻¹) (β := c * e * (c * d + -1 * a * e * s)⁻¹) (fun v => by ring) fun z => ?_⟩
      · simp only [a0, sd, D0, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
      have e0 : e = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (inv_ne_zero D0))).resolve_left c0
      subst e0
      have d0 : d ≠ 0 := fun z => D0 (by rw [z]; ring)
      rw [show c * d + -1 * a * 0 * s = c * d by ring]
      field_simp
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  have O := InterpretationLawsNearPoint.complexWithHeads E
  obtain ⟨a0, c0, -, ⟨-, sd⟩, D0⟩ := hc
  have s2 := L.root_sq _ sd
  have s0 : (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨sd, mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)⟩).2.2.2
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * c * a⁻¹) 2 = s at *
  have s3 : a * s ^ 2 = -c := by rw [s2]; field_simp
  have Pd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((d + e * v)) m := hF.mono fun v h => h.1.1
  have Xd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((a + c * v ^ 2)) 2 ∧ (a + c * v ^ 2) ≠ 0 := hF.mono fun v h => L.radicand_ne_zero_of_root_ne_zero h.1.2
  have eR : ∀ v, (c * (d + e * v) * (c * d + -1 * a * e * s)⁻¹) = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := fun v => by ring
  have Rd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v)) m := hF.mono fun v h => by rw [← eR]; exact .inl h.2.2
  have cP : ContinuousAt (fun v => (d + e * v)) t := by fun_prop
  have cX : ContinuousAt (fun v => (a + c * v ^ 2)) t := by fun_prop
  have dP : ∀ v, HasStrictDerivAt (fun v => (d + e * v)) e v := fun v => (((hasStrictDerivAt_id v).const_mul e).const_add d).congr_deriv (by simp)
  obtain ⟨ρ, ρ0, hρ⟩ := L.exists_eventually_pow_const_mul_eq (f' := fun _ => e) (mul_ne_zero c0 (inv_ne_zero D0)) (.of_forall dP) Pd Rd
  have w0 : a⁻¹ ≠ 0 := inv_ne_zero a0
  have ws : ∀ v, (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := fun v => by field_simp
  have Wd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a⁻¹ * (a + c * v ^ 2)) 2 := hF.mono fun v h => by rw [← ws]; exact rootDefined_complex_of_mem_slitPlane E h.2.1
  obtain ⟨σ, σ0, -, hσ⟩ := L.exists_eventually_root_const_mul_eq w0 cX Xd Wd
  have hU : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (((1 + -1 * s * v) * 2⁻¹)) 2 ∧ ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ ((FieldInterpretation.complex.withHeadInterpretation E).rootDefined (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 ∧ 1 + -1 * ((1 + -1 * s * v) * 2⁻¹) ≠ 0) ∧ (FieldInterpretation.complex.withHeadInterpretation E).root (a⁻¹ * (a + c * v ^ 2)) 2 = 2 * ((FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 * (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2) := by
    filter_upwards [Wd, Xd] with v h1 h2
    have e1 : a⁻¹ * (a + c * v ^ 2) = 4 * (((1 + -1 * s * v) * 2⁻¹) * (1 + -1 * ((1 + -1 * s * v) * 2⁻¹))) := by
      field_simp; linear_combination (4 * v ^ 2) * s3
    rw [e1] at h1 ⊢
    have := O.root_const_mul_mul_of_add_eq_one (by simpa using O.lt_nat 4 (by norm_num)) h1 (fun z => mul_ne_zero w0 h2.2 (by rw [e1, z, mul_zero])) (by ring)
    rwa [O.sqrt_four_eq_two] at this
  have hs := L.eventually_hasStrictDerivAt_root_comp (u := fun v => ((1 + -1 * s * v) * 2⁻¹)) (u' := fun _ => (-1 * s * 2⁻¹)) (hU.mono fun v h => ⟨((((hasStrictDerivAt_id v).const_mul (-1 * s)).const_add 1).mul_const 2⁻¹).congr_deriv (by simp), h.1⟩)
  refine ⟨2 * a * s * σ * (c * ρ)⁻¹, fun v => (-1 * s * 2⁻¹) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2)⁻¹, ?_⟩
  filter_upwards [hF, Pd, Xd, Rd, hρ, hσ.and Wd, hU, hs] with v h P1 ⟨X1, X0⟩ hR hρ hσ ⟨⟨U1, U0⟩, ⟨V1, V0⟩, hUV⟩ ⟨r0, r2, dy⟩
  have P0 := L.pow.ne_zero _ _ P1
  have rP := L.alg.ne_zero _ _ P1
  have rX := (L.root_sq_eq_and_root_ne_zero ⟨X1, X0⟩).2.2.2
  have rV := (L.root_sq_eq_and_root_ne_zero ⟨V1, V0⟩).2.2.2
  have R0 : (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) ≠ 0 := mul_ne_zero (mul_ne_zero c0 (inv_ne_zero D0)) P0
  have t1 : 1 + 2 * a * e * s * (((1 + -1 * s * v) * 2⁻¹)) * (c * d + -1 * a * e * s)⁻¹ = (c * (c * d + -1 * a * e * s)⁻¹) * (d + e * v) := by
    have h9 := mul_inv_cancel₀ D0
    linear_combination -h9 - e * v * (c * d + -1 * a * e * s)⁻¹ * s3
  obtain ⟨hσ, HW2⟩ := hσ
  have ws : (1 + c * v ^ 2 * a⁻¹) = a⁻¹ * (a + c * v ^ 2) := by field_simp
  have h := h.1
  simp only [r2, t1, eR v, ws, hρ, hσ]
  rw [hσ] at hUV
  have n1 := mul_ne_zero ρ0 rP
  refine ⟨⟨?_, dy, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) s0) (inv_ne_zero two_ne_zero)) (inv_ne_zero (mul_ne_zero two_ne_zero r0))⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [a0, sd, U1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · simp only [a0, c0, sd, D0, HW2, h.1, X1, hR, rX, n1, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = gP at *
    field_simp
  · simp only [a0, sd, D0, hR, V1, rV, not_false_eq_true, and_self, and_true, true_and, or_true, true_or, mul_eq_zero, or_false, two_ne_zero]
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (((1 + -1 * s * v) * 2⁻¹)) 2 = gU at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (1 + -1 * ((1 + -1 * s * v) * 2⁻¹)) 2 = gV at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((a + c * v ^ 2)) 2 = gX at *
    generalize (PowerExtension.complexWithHeads E).pow ((d + e * v)) m = gP at *
    field_simp
    linear_combination -c * hUV + σ * gX * s3

theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument.heads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument.heads]) (fun E => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    intro env hc _
    have hc := L.allConditionsHold_of_conditions hc
    simp only [definedWithPowers_undefinedOnBranchCutsOf_real, List.mem_singleton, forall_eq]
    simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp only [rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument] at hc ⊢
    read_rule at hc ⊢
    try rw [show (PowerExtension.realWithHeads E).pow (env "b") 2 = env "b" ^ 2 by simpa using L.pow.pow_int (env "b") 2] at hc
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hc ⊢
    obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ 0 < a + b * s + c * s ^ 2 := exists_pos_quadratic_pos hc.1 hc.2
    refine ⟨s, ?_⟩
    have k : ContinuousAt (fun v : ℝ => a + b * v + c * v ^ 2) s := by fun_prop
    filter_upwards [k.eventually_const_lt hs, eventually_gt_nhds s0] with v h1 h2
    exact ⟨⟨.inl h2, ⟨by simp [intValue?_eq_some_iff], h1.le⟩, (Real.sqrt_pos.2 h1).ne'⟩, h2⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (F := rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument.body) (fun ρ => 0 < ρ "x") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
    exact ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, (h2 _ (List.mem_singleton.2 rfl)).2⟩
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hF ⊢
  have Z := PowersOfRoots.realWithHeads E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (FieldInterpretation.real.withHeadInterpretation E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, ⟨⟨by simp [intValue?_eq_some_iff], h.2.le⟩, h.2.ne'⟩⟩
  have hs := L.eventually_hasStrictDerivAt_root_comp hv
  refine ⟨2, fun v => 1 * (2 * (FieldInterpretation.real.withHeadInterpretation E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (FieldInterpretation.real.withHeadInterpretation E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).root v 2) (2 * m + 1) = (PowerExtension.realWithHeads E).pow v m * (FieldInterpretation.real.withHeadInterpretation E).root v 2 := by
    have h1 := (L.alg.add ((FieldInterpretation.real.withHeadInterpretation E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).root v 2) 1 = (FieldInterpretation.real.withHeadInterpretation E).root v 2 := by simpa using L.pow.pow_int ((FieldInterpretation.real.withHeadInterpretation E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.1.2⟩, ?_⟩
  have x0 := h.1.2.2
  field_simp

theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨.of_forall fun _ => trivial, .inl (HasNonzeroDerivativeNear.var t)⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at hF ⊢
  have Z := PowersOfRoots.complexWithHeads E
  have hv : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => v) 1 v ∧ (FieldInterpretation.complex.withHeadInterpretation E).rootDefined v 2 ∧ v ≠ 0 :=
    hF.mono fun v h => ⟨hasStrictDerivAt_id v, ⟨rootDefined_complex_of_mem_slitPlane E h.2, Complex.slitPlane_ne_zero h.2⟩⟩
  have hs := L.eventually_hasStrictDerivAt_root_comp hv
  refine ⟨2, fun v => 1 * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root v 2)⁻¹, ?_⟩
  filter_upwards [hF, hv, hs] with v h hv ⟨r0, r2, dy⟩
  have r4 : (FieldInterpretation.complex.withHeadInterpretation E).root v 2 ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, r2]
  obtain ⟨-, vd, v0⟩ := hv
  have hm : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) (2 * m + 1) = (PowerExtension.complexWithHeads E).pow v m * (FieldInterpretation.complex.withHeadInterpretation E).root v 2 := by
    have h1 := (L.alg.add ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) (2 * m) 1 (Z.defined _ _ vd v0) (Z.defined _ _ vd v0)).2
    have h2 : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) 1 = (FieldInterpretation.complex.withHeadInterpretation E).root v 2 := by simpa using L.pow.pow_int ((FieldInterpretation.complex.withHeadInterpretation E).root v 2) 1
    rw [h1, h2, Z.pow _ _ vd v0]
  rw [r2, r4, hm]
  refine ⟨⟨vd, dy, by simp [r0]⟩, rfl, ⟨.inr (Z.defined _ _ vd v0), h.1.2⟩, ?_⟩
  have x0 := h.1.2.2
  field_simp

end OSR.Rubi
