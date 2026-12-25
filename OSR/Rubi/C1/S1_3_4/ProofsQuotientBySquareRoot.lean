module

public import OSR.Rubi.C1.S1_3_4.Stated3
public import OSR.Toolkit.EvenPolynomials
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SquareRootSubstitution
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Rubi section 1.3.4: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule11_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I) (E : RootEdge I)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals rule11.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule11] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e at hc hF ⊢
  have T2 : I.toInt? (2 : 𝕜) = some 2 := toInt?_ofNat I 2
  have T : ∀ v : 𝕜, ∃ n : ℤ, some 2 = some n ∧ (n < 0 → ¬v = 0) := fun v => ⟨2, rfl, by norm_num⟩
  have p2 : ∀ v : 𝕜, P.pow v 2 = v ^ (2 : ℤ) := fun v => by simpa using L.pow.pow_int v 2
  have vP : Heads.IsPoly (⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩ : PFun 𝕜) := (hP _ _).1 hc.1.2
  have vN := natDegree_eq hX (f := ⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩) 2 (hc.2.2.1.2.trans Nat.cast_ofNat.symm)
  have vD : ∀ w, I.ext.fnDefined "v" [w] := fun w => (vP.choose_spec w).1
  obtain ⟨⟨v0, v2, v4⟩, vE⟩ := eval_even_quartic hC (g := ⟨fun v => I.ext.fn "v" [v ^ (2 : ℤ)], fun v =>
    (∃ n : ℤ, some 2 = some n ∧ (n < 0 → ¬v = 0)) ∧ I.ext.fnDefined "v" [v ^ (2 : ℤ)]⟩) vP
    (fun x => ⟨by simp only [vD, T, and_self], by norm_cast⟩) (vN ▸ by norm_num)
  simp only [Heads.coefficient] at v0 v2 v4 vE
  simp only [T2, T, p2, vD, true_and, and_true, true_or, exists_const] at hF hc v0 v2 v4 vE ⊢
  simp only [T2, v0, v2, v4, true_and, and_true] at hF hc ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [0] = α at hF hc vE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [2] = β at hF hc vE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [4] = γ at hF hc vE ⊢
  have hR : ∀ w, HasStrictDerivAt (fun x => I.ext.fn "v" [x ^ (2 : ℤ)]) (2 * β * w + 4 * γ * w ^ 3) w := fun w => by
    simp only [vE]
    exact ((((hasStrictDerivAt_id w).fun_pow 2).const_mul β).const_add α |>.fun_add (((hasStrictDerivAt_id w).fun_pow 4).const_mul γ)).congr_deriv
      (by simp; ring)
  obtain ⟨-, a0, -, hg, d0⟩ := hc
  refine ⟨α * d⁻¹, fun v => (α - γ * v ^ 4) * (I.root (I.ext.fn "v" [v ^ (2 : ℤ)]) 2 ^ 3)⁻¹, ?_⟩
  filter_upwards [hF.eventually_nhds] with v hF
  obtain ⟨r, h0⟩ := hF.self_of_nhds
  have X0 : α - γ * v ^ 4 ≠ 0 := fun h => mul_ne_zero a0 h0 (by linear_combination d * h + v ^ 4 * hg)
  have sq := (Q.sq _ r).trans (vE v)
  have r0 : I.root (I.ext.fn "v" [v ^ (2 : ℤ)]) 2 ≠ 0 := by
    intro h
    rw [h] at sq
    by_cases hd : β ^ 2 - 4 * α * γ = 0
    · have e1 : 2 * α + β * v ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination v ^ 4 * hd - 4 * α * sq)
      exact X0 (by linear_combination e1 + sq)
    · exact rootEdge_quartic E (hF.mono fun w hw => vE w ▸ hw.1) a0 hd (by linear_combination -sq)
  have hd := L.strict_over_sqrt Q (hasStrictDerivAt_id v) (hR v) r r0
  simp only [id] at hd
  generalize I.root (I.ext.fn "v" [v ^ (2 : ℤ)]) 2 = R at sq r0 hd ⊢
  have k2 : 1 + -1 * 2 * β * (v * R⁻¹) ^ 2 + (β ^ 2 + -1 * 4 * α * γ) * (v * R⁻¹) ^ 4 = (α - γ * v ^ 4) ^ 2 * (R ^ 4)⁻¹ := by
    field_simp
    linear_combination (R ^ 2 + α + β * v ^ 2 + γ * v ^ 4 - 2 * β * v ^ 2) * sq
  rw [k2]
  refine ⟨⟨⟨r, r0⟩, hd.congr_deriv (by rw [vE]; ring), mul_ne_zero X0 (inv_ne_zero (pow_ne_zero 3 r0))⟩, ⟨d0, rfl⟩,
    mul_ne_zero (pow_ne_zero 2 X0) (inv_ne_zero (pow_ne_zero 4 r0)), ?_⟩
  have k3 : d * (α - γ * v ^ 4) = α * (d + e * v ^ 4) := by linear_combination -v ^ 4 * hg
  generalize α - γ * v ^ 4 = X at X0 k3 ⊢
  generalize d + e * v ^ 4 = Y at h0 k3 ⊢
  field_simp
  linear_combination k3

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule11_subst (Laws.realWith E) (.real E) (.realWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl) (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    rule11_subst (Laws.complexWith E) (.complex E) (.complexWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl) (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

end OSR.Rubi.S1_3_4
