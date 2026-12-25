module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.MonomialTower
import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# The factor `√(s u²)/u` in front of a new integral

`eventually_root_sq_ratio_eq_const` shows that it is constant near a point. `hasStrictDerivAt_natural_root_complex` and `exists_quadratic_root_substitution_complex` are the
substitutions `y = D^(1/k)` over ℂ that such factors come from. The `varies_…` lemmas show that the cuts are thin.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `√(s u²)/u` is constant near a point around which it has a value. -/

theorem eventually_root_sq_ratio_eq_const {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} (Q : SquareRootLaws I) {G u u' : 𝕜 → 𝕜} {s t : 𝕜} (hs : s ≠ 0)
    (hG : ∀ v, G v = s * u v ^ 2) (h : ∀ᶠ v in 𝓝 t, HasDerivAt u (u' v) v ∧ I.rootDefined (G v) 2 ∧ u v ≠ 0) :
    ∀ᶠ v in 𝓝 t, I.root (G v) 2 * (u v)⁻¹ = I.root (G t) 2 * (u t)⁻¹ := by
  refine eventually_const_of_hasDerivAt_zero (κ := fun v => I.root (G v) 2 * (u v)⁻¹) ?_
  filter_upwards [h] with v ⟨hu, hd, u0⟩
  have G0 : G v ≠ 0 := hG v ▸ mul_ne_zero hs (pow_ne_zero 2 u0)
  have sq := Q.sq _ hd
  have r0 : I.root (G v) 2 ≠ 0 := fun h => G0 (by rw [← sq, h]; simp)
  have hG' : HasDerivAt G (s * (2 * u v * u' v)) v := by
    rw [show G = fun v => s * u v ^ 2 from funext hG]
    exact ((hu.fun_pow 2).const_mul s).congr_deriv (by simp)
  refine ((HasDerivAt.comp v (Q.deriv _ hd G0) hG').mul (hu.inv u0)).congr_deriv ?_
  simp only [Function.comp, Pi.inv_apply]
  have e := sq.trans (hG v)
  generalize I.root (G v) 2 = R at r0 e ⊢
  field_simp
  linear_combination -(u' v) * e

theorem rootDefined_complex_of_mem_slitPlane (E : HeadInterpretation ℂ) {z : ℂ} (h : z ∈ Complex.slitPlane) : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩

/-- The substitution `y = D^(1/k)` over ℂ, off the cut of the power. -/

theorem hasStrictDerivAt_natural_root_complex (E : HeadInterpretation ℂ) {D : ℂ → ℂ} {D' v κ : ℂ} {k : ℕ} (hk : k ≠ 0) (hκ : κ = k) (hD : HasStrictDerivAt D D' v)
    (hs : D v ∈ Complex.slitPlane) :
    (PowerExtension.complexWithHeads E).powDefined (D v) (1 * κ⁻¹) ∧
      HasStrictDerivAt (fun w => (PowerExtension.complexWithHeads E).pow (D w) (1 * κ⁻¹))
        (κ⁻¹ * (PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹) * D' * (D v)⁻¹) v ∧
      (PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹) ≠ 0 ∧ (PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹) ^ k = D v ∧
      (∀ n : ℕ, (PowerExtension.complexWithHeads E).pow (D v) (n * κ⁻¹) = (PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹) ^ n) ∧
      ∀ s, (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹)) s ∧
        (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow (D v) (1 * κ⁻¹)) s = (PowerExtension.complexWithHeads E).pow (D v) (κ⁻¹ * s) := by
  subst hκ
  have L := InterpretationLaws.complexWithHeads E
  have k0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have T : PowersOfPowerMultiplyAt (PowerExtension.complexWithHeads E) (D v) (k : ℂ)⁻¹ := by
    have := PowersOfPowerMultiplyAt.complex hs (r := (k : ℝ)⁻¹) (by
      rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk))
    exact .complexWithHeads E (by simpa using this)
  have h1 : (PowerExtension.complexWithHeads E).powDefined (D v) (1 * (k : ℂ)⁻¹) := .inl hs
  have y0 := L.alg.ne_zero _ _ h1
  have D0 := Complex.slitPlane_ne_zero hs
  have hn : ∀ n : ℕ, (PowerExtension.complexWithHeads E).pow (D v) (n * (k : ℂ)⁻¹) = (PowerExtension.complexWithHeads E).pow (D v) (1 * (k : ℂ)⁻¹) ^ n := by
    intro n
    rw [mul_comm, ← (T n).2, one_mul]
    simpa using L.pow.pow_int ((PowerExtension.complexWithHeads E).pow (D v) (k : ℂ)⁻¹) (n : ℤ)
  refine ⟨h1, (hasStrictDerivAt_powerExtension_comp L.pow hD h1).congr_deriv (by ring), y0, ?_, hn, fun s => by rw [one_mul]; exact T s⟩
  rw [← hn, mul_inv_cancel₀ k0]
  exact L.pow.pow_one _

theorem hasNonzeroDerivativeNear_const_mul_sq {t k : ℂ} (hk : k ≠ 0) {f : ℂ → ℂ} (hf : ∀ v, f v = k * v ^ 2) : HasNonzeroDerivativeNear t f := by
  rw [show f = fun v => k * v ^ 2 from funext hf]
  refine hasNonzeroDerivativeNear_of_hasDerivAt (f' := fun v => k * (2 * v)) (fun v => ((hasDerivAt_pow 2 v).const_mul k).congr_deriv (by simp)) ?_
  refine (eventually_ne_zero_linear 0 (b := (1 : ℂ)) one_ne_zero t).mono fun v hv => ?_
  exact mul_ne_zero hk (mul_ne_zero two_ne_zero (by simpa using hv))

theorem hasNonzeroDerivativeNear_of_quadratic {t a b c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} (hf : ∀ v, f v = a + b * v + c * v ^ 2) : HasNonzeroDerivativeNear t f := by
  rw [show f = fun v => a + b * v + c * v ^ 2 from funext hf]
  refine hasNonzeroDerivativeNear_of_hasDerivAt (f' := fun v => b + 2 * c * v) (fun v => ?_) (eventually_ne_zero_linear b (mul_ne_zero two_ne_zero hc) t)
  exact ((((hasDerivAt_id v).const_mul b).const_add a).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv (by simp; ring)

/-- The substitution `y = Q^(1/k)` for a quadratic `Q` with derivative `W`: `W² = b² - 4 a c + 4 c Q`, and `√(W²)/W` is
constant where `W²` is off the cut. -/

theorem exists_quadratic_root_substitution_complex (E : HeadInterpretation ℂ) {a b c p κ t : ℂ} {k : ℕ} (hk : k ≠ 0) (hκ : κ = k)
    (hF : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 ∈ Complex.slitPlane ∧ (b + 2 * c * v) ^ 2 ∈ Complex.slitPlane) :
    ∃ C : ℂ, ∃ y' : ℂ → ℂ, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (a + b * v + c * v ^ 2) (1 * κ⁻¹) ∧
      HasStrictDerivAt (fun w => (PowerExtension.complexWithHeads E).pow (a + b * w + c * w ^ 2) (1 * κ⁻¹)) (y' v) v ∧ y' v ≠ 0 ∧
      (FieldInterpretation.complex.withHeadInterpretation E).rootDefined ((b + 2 * c * v) ^ 2) 2 ∧ b + 2 * c * v ≠ 0 ∧
      κ * (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2 * (b + 2 * c * v)⁻¹ = C ∧
      (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹)) (κ * (p + 1) + -1 * 1) ∧
      (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹) ^ k = a + b * v + c * v ^ 2 ∧
      (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2 ≠ 0 ∧
      (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) p =
        C * ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹)) (κ * (p + 1) + -1 * 1) *
          ((FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2)⁻¹ * y' v) := by
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  have κ0 : κ ≠ 0 := hκ ▸ Nat.cast_ne_zero.2 hk
  have hW : ∀ v : ℂ, HasDerivAt (fun v => b + 2 * c * v) (2 * c) v := fun v => by
    simpa using ((hasDerivAt_id v).const_mul (2 * c)).const_add b
  have W0 : ∀ v : ℂ, (b + 2 * c * v) ^ 2 ∈ Complex.slitPlane → b + 2 * c * v ≠ 0 := fun v h h0 =>
    Complex.slitPlane_ne_zero h (by rw [h0]; simp)
  have hC := eventually_root_sq_ratio_eq_const (t := t) (u := fun v => b + 2 * c * v) (u' := fun _ => 2 * c) (s := 1)
    (G := fun v => (b + 2 * c * v) ^ 2) Q one_ne_zero (fun v => (one_mul _).symm)
    (hF.mono fun v h => ⟨hW v, rootDefined_complex_of_mem_slitPlane E h.2, W0 v h.2⟩)
  refine ⟨κ * (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * t) ^ 2) 2 * (b + 2 * c * t)⁻¹,
    fun v => κ⁻¹ * (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹) * (b + 2 * c * v) * (a + b * v + c * v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hC] with v ⟨h1, h2⟩ hC
  have hD : HasStrictDerivAt (fun w : ℂ => a + b * w + c * w ^ 2) (b + 2 * c * v) v :=
    ((((hasStrictDerivAt_id v).const_mul b).const_add a).fun_add (((hasStrictDerivAt_id v).fun_pow 2).const_mul c)).congr_deriv (by simp; ring)
  obtain ⟨y1, hd, y0, yk, -, T⟩ := hasStrictDerivAt_natural_root_complex E hk hκ hD h1
  have w0 := W0 v h2
  have D0 := Complex.slitPlane_ne_zero h1
  have r1 := rootDefined_complex_of_mem_slitPlane E h2
  have r0 : (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero h2 (by
    rw [← Q.sq _ r1, h]; simp)
  have hC' : κ * (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2 * (b + 2 * c * v)⁻¹ =
      κ * (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * t) ^ 2) 2 * (b + 2 * c * t)⁻¹ := by linear_combination κ * hC
  refine ⟨y1, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero κ0) y0) w0) (inv_ne_zero D0), r1, w0, hC', (T _).1, yk, r0, ?_⟩
  have e1 : (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (κ⁻¹ * (κ * (p + 1) + -1 * 1)) *
      (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹) = (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) p * (a + b * v + c * v ^ 2) := by
    rw [← (L.alg.add _ _ _ (.inl h1) (.inl h1)).2, show κ⁻¹ * (κ * (p + 1) + -1 * 1) + 1 * κ⁻¹ = p + 1 by field_simp; ring,
      (L.alg.add _ _ _ (.inl h1) (.inl h1)).2, L.pow.pow_one]
  rw [← hC', (T _).2]
  generalize (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (κ⁻¹ * (κ * (p + 1) + -1 * 1)) = X at e1 ⊢
  generalize (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * κ⁻¹) = Y at e1 y0 ⊢
  generalize (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) p = Z at e1 ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root ((b + 2 * c * v) ^ 2) 2 = R at r0 ⊢
  generalize a + b * v + c * v ^ 2 = D at e1 D0 ⊢
  generalize b + 2 * c * v = W at w0 ⊢
  field_simp
  linear_combination -e1

theorem hasNonzeroDerivativeNear_square_linear {t b c : ℂ} (hc : c ≠ 0) : HasNonzeroDerivativeNear t fun v => (b + 2 * c * v) ^ 2 :=
  hasNonzeroDerivativeNear_of_quadratic (a := b ^ 2) (b := 4 * b * c) (c := 4 * c ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) fun v => by ring

theorem hasNonzeroDerivativeNear_const_div_even_quadratic {t a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun v => a * (a + b * v ^ 2)⁻¹ := by
  refine ⟨fun v => a * (-(b * (2 * v)) / (a + b * v ^ 2) ^ 2), ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, eventually_ne_zero_linear 0 (b := (1 : ℂ)) one_ne_zero t] with v hv v0
  have hD : HasDerivAt (fun v : ℂ => a + b * v ^ 2) (b * (2 * v)) v := (((hasDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have v0 : v ≠ 0 := by simpa using v0
  exact ⟨(hD.fun_inv hv).const_mul a, mul_ne_zero ha (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hb (mul_ne_zero two_ne_zero v0))) (pow_ne_zero 2 hv))⟩

/-- `holdsForAllExponentsWithHeads_substitution_off_branch_cuts` for a rule whose heads have a meaning. -/

theorem holdsForAllExponentsWithHeads_substitution_off_branch_cuts_of_admits {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" r.conditions r.body (e :: es))
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedOnBranchCutsOf r.body (e :: es)) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact h E hE

end OSR.Toolkit
