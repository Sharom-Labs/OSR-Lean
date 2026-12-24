module

public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LocalFactor

@[expose] public section

/-!
# Substitutions with a factor that is constant only near each point

* `Laws.subst_local`: a substitution with a factor that is constant only near each point, such as (u x)^m/(v x)^m;
* `holdsFX_subst_cut`, `read_cutAway`: the same over ℂ, with the branch cut of one expression left out;
* `ratio_near_complex`, `ratio_near_real`: the quotient of the powers of two multiples of each other is constant near each point;
* `Laws.pow_recip`, `Laws.pow_scaled_recip`: powers of 1/x and of d/x;
* `ratio_recip_complex`, `ratio_recip_real`: (e x)^m (d/x)^m is constant near each point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- **A substitution with a factor that is constant only near each point.**  `F'` is the integrand `F`, possibly with
points left out; `Q` says what is known away from them. -/
theorem Laws.subst_local (L : Laws I P) {F F' κe H g : Expr} {n : String} {cs : List Cond} (Q : (String → 𝕜) → Prop)
    (hn : n ≠ "x" ∧ (κe.varList.all fun k => decide (k ≠ n)) = true)
    (hF' : ∀ ρ, DefinedF I P ρ F' → Dom I P ρ F ∧ Q ρ) (hv : ∀ ρ, evalF I P ρ F' = val I P ρ F)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F ∧ Q (Function.update env "x" v)) →
      ∃ (C : 𝕜) (y' : 𝕜 → 𝕜), ∀ᶠ v in 𝓝 t,
        (Dom I P (Function.update env "x" v) g ∧
          HasStrictDerivAt (fun w => val I P (Function.update env "x" w) g) (y' v) v ∧ y' v ≠ 0) ∧
        (Dom I P (Function.update env "x" v) κe ∧ val I P (Function.update env "x" v) κe = C) ∧
        Dom I P (Function.update env "x" (val I P (Function.update env "x" v) g)) H ∧
        val I P (Function.update env "x" v) F =
          C * (val I P (Function.update env "x" (val I P (Function.update env "x" v) g)) H * y' v)) :
    AntiderivSubstHoldsF I P "x" cs F' (.app2 .mul κe (.var n)) [(n, H)] [(n, g)] := by
  refine antiderivSubstHoldsF_local hn.1 fun env hc =>
    ⟨fun v => val I P (Function.update env "x" v) κe, fun v => val I P (Function.update env "x" v) g, fun t ht => ?_⟩
  obtain ⟨C, y', hy⟩ := h env (L.conds hc) t (ht.mono fun v hv => hF' _ hv)
  refine ⟨hy.mono fun v hv => hv.2.1.2.trans hy.self_of_nhds.2.1.2.symm, ?_⟩
  filter_upwards [hy] with v ⟨h1, h2, h3, h4⟩
  have r : ∀ E : String → 𝕜, Off env E "x" n → E "x" = v → _ := fun E hE hx =>
    L.val_congr (ρ := E) (ρ' := Function.update env "x" v) κe fun k hk => by
      by_cases k1 : k = "x"
      · subst k1; simp [hx]
      · rw [Function.update_of_ne k1]
        exact hE k k1 (of_decide_eq_true (List.all_eq_true.1 hn.2 k hk))
  refine ⟨⟨(L.read _ _).2.2 h1.1, (L.read _ _).1⟩, fun E hE hx => ⟨(L.read _ _).2.2 ((r E hE hx).2.2 h2.1),
    (L.read _ _).1.trans (r E hE hx).1⟩, (L.read _ _).2.2 h3, y' v, h1.2.1, h1.2.2, ?_⟩
  rw [hv, (L.read _ _).1, h4, h2.2]

end

/-- `Laws.subst_local` for a rule over ℂ that leaves out the branch cuts of some expressions. -/
theorem holdsFX_subst_cut {hs : List HeadSem} {r : CRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions r.body (e :: es))
    (h : ∀ E : Ext ℂ, AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions (cutAway r.body (e :: es)) r.result r.integrals r.substs) :
    CRule.HoldsFX hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
  exact h E

/-- The integrand off the cut of one expression. -/
theorem read_cutAway (E : Ext ℂ) (F e : Expr) (ρ : String → ℂ)
    (h : DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) ρ (cutAway F [e])) :
    Dom (Interp.complex.withExt E) (PowerExt.complexWith E) ρ F ∧
      val (Interp.complex.withExt E) (PowerExt.complexWith E) ρ e ∈ Complex.slitPlane := by
  have L := Laws.complexWith E
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex F [e]).1 h
  exact ⟨(L.read _ _).2.1 h1, (L.read _ _).1 ▸ (h2 e (by simp)).2⟩

/-- `u ^ m = ω w ^ m` near a point over ℂ, for `u = c w`, if `w` is off the branch cut. -/
theorem ratio_near_complex (E : Ext ℂ) {u v : ℂ → ℂ} {c m x : ℂ} (hv : ContinuousAt v x) (c0 : c ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, u y = c * v y ∧ (PowerExt.complexWith E).powDefined (u y) m ∧ v y ∈ Complex.slitPlane) :
    ∃ ω : ℂ, ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ (PowerExt.complexWith E).powDefined (v y) m ∧
      (PowerExt.complexWith E).pow (u y) m = ω * (PowerExt.complexWith E).pow (v y) m := by
  obtain ⟨ω, -, hω⟩ := (SplitLaws.complex E).split (fun _ => hv) c0 (.inr c0) h
  refine ⟨ω, ?_⟩
  filter_upwards [hω, h] with y ⟨h1, h2⟩ h3
  exact ⟨Complex.slitPlane_ne_zero h3.2.2, h1, by simpa using h2 0⟩

/-- `u ^ m = ω |w| ^ m` near a point over ℝ, for `u = c w`. -/
theorem ratio_near_real (E : Ext ℝ) {u v : ℝ → ℝ} {c m x : ℝ} (hv : ContinuousAt v x)
    (h : ∀ᶠ y in 𝓝 x, u y = c * v y ∧ (PowerExt.realWith E).powDefined (u y) m) :
    ∃ ω : ℝ, ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ (PowerExt.realWith E).powDefined |v y| m ∧
      (PowerExt.realWith E).pow (u y) m = ω * (PowerExt.realWith E).pow |v y| m := by
  have hu : ContinuousAt u x := (hv.const_mul c).congr (h.mono fun y h => h.1.symm)
  obtain ⟨s, hs⟩ := rpow_near (p := m) hu h.self_of_nhds.2
  refine ⟨s * |c| ^ m, ?_⟩
  filter_upwards [h, hs] with y ⟨h1, _⟩ ⟨h3, h4⟩
  have v0 : v y ≠ 0 := fun h0 => h3 (by rw [h1, h0, mul_zero])
  refine ⟨v0, .inl (abs_pos.2 v0), ?_⟩
  change u y ^ m = s * |c| ^ m * |v y| ^ m
  rw [h4, h1, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A power of the reciprocal `1/x`. -/
theorem Laws.pow_recip (L : Laws I P) (J : PowerIdentities I P) {x p : 𝕜} (h : P.powDefined x p) :
    P.powDefined x⁻¹ p ∧ P.pow x⁻¹ p = (P.pow x p)⁻¹ := by
  obtain ⟨h1, h2⟩ := J.inv _ _ (L.dom_neg h)
  rw [neg_neg] at h1 h2
  exact ⟨h1, h2.trans (L.pow_neg h)⟩

/-- `(1/x) ^ q = x ^ n` for `q = -n`, as in the integrands of the rules. -/
theorem PowerIdentities.pow_recip_neg (J : PowerIdentities I P) {x n q : 𝕜} (h : P.powDefined x n) (hq : q = -n) :
    P.powDefined x⁻¹ q ∧ P.pow x⁻¹ q = P.pow x n := hq ▸ J.inv _ _ h

/-- `(d / x) ^ p = d ^ p / x ^ p` for an integer `p` or for `d > 0`. -/
theorem Laws.pow_scaled_recip (L : Laws I P) (O : NearLaws I P) (J : PowerIdentities I P) {d x p : 𝕜}
    (d0 : d ≠ 0) (hd : (∃ k : ℤ, p = k) ∨ I.lt 0 d) (h : P.powDefined x p) :
    P.powDefined d p ∧ P.powDefined (d * x⁻¹) p ∧ P.pow (d * x⁻¹) p = P.pow d p * (P.pow x p)⁻¹ := by
  obtain ⟨h1, h2⟩ := L.pow_recip J h
  have h3 := O.scale_mul _ _ _ hd d0 h1
  obtain ⟨h4, -, h5⟩ := O.scale _ _ _ hd h3
  exact ⟨h4, h3, by rw [h5, h2]⟩

/-- `y ^ (m + 2) = y ^ m y ^ 2`. -/
theorem Laws.pow_add_two (L : Laws I P) {y m : 𝕜} (h : P.powDefined y m) :
    P.powDefined y (m + 2) ∧ P.pow y (m + 2) = P.pow y m * y ^ 2 := by
  have := L.shift (e := m + 2) 1 2 h rfl (by push_cast; ring) rfl
  simpa using this

theorem hasStrictDerivAt_scaled_recip (d : 𝕜) {x : 𝕜} (h : x ≠ 0) :
    HasStrictDerivAt (fun w => d * w⁻¹) (-d * (x ^ 2)⁻¹) x :=
  ((hasStrictDerivAt_inv h).const_mul d).congr_deriv (by ring)
end

/-- `(e x) ^ m (d / x) ^ m` is constant near a point over ℂ, if `d / x` is off the branch cut. -/
theorem ratio_recip_complex (E : Ext ℂ) {e d m t : ℂ} (h : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (e * x) m ∧
      d * x⁻¹ ∈ Complex.slitPlane) :
    ∃ ω : ℂ, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ (PowerExt.complexWith E).powDefined (d * x⁻¹) m ∧
      (PowerExt.complexWith E).pow (e * x) m = ω * ((PowerExt.complexWith E).pow (d * x⁻¹) m)⁻¹ := by
  have L := Laws.complexWith E
  have h0 : ∀ x, d * x⁻¹ ∈ Complex.slitPlane → d ≠ 0 ∧ x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (Complex.slitPlane_ne_zero hx), fun h0 => right_ne_zero_of_mul (Complex.slitPlane_ne_zero hx) (by rw [h0, inv_zero])⟩
  obtain ⟨d0, t0⟩ := h0 _ h.self_of_nhds.2
  have e0 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h.self_of_nhds.1)
  have k : ∀ x : ℂ, (d * x⁻¹)⁻¹ = d⁻¹ * x := fun x => by rw [mul_inv, inv_inv]
  obtain ⟨ω, hω⟩ := ratio_near_complex E (u := fun x => e * x) (v := fun x => d⁻¹ * x) (c := e * d) (m := m) (x := t)
    (by fun_prop) (mul_ne_zero e0 d0) (h.mono fun x hx => ⟨by field_simp, hx.1, k x ▸ reciprocal_mem_slitPlane hx.2⟩)
  refine ⟨ω, ?_⟩
  filter_upwards [h, hω] with x h1 ⟨h2, h3, h4⟩
  obtain ⟨h5, h6⟩ := L.pow_recip (.complexWith E) h3
  rw [← k, inv_inv] at h5 h6
  exact ⟨(h0 _ h1.2).2, h5, by rw [h4, ← k, h6, inv_inv]⟩

/-- `(e x) ^ m |d / x| ^ m` is constant near a point over ℝ. -/
theorem ratio_recip_real (E : Ext ℝ) {e d m t : ℝ} (d0 : d ≠ 0) (h : ∀ᶠ x in 𝓝 t, (PowerExt.realWith E).powDefined (e * x) m) :
    ∃ ω : ℝ, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ (PowerExt.realWith E).powDefined |d * x⁻¹| m ∧
      (PowerExt.realWith E).pow (e * x) m = ω * ((PowerExt.realWith E).pow |d * x⁻¹| m)⁻¹ := by
  obtain ⟨ω, hω⟩ := ratio_near_real E (u := fun x => e * x) (v := fun x => d⁻¹ * x) (c := e * d) (m := m) (x := t)
    (by fun_prop) (h.mono fun x hx => ⟨by field_simp, hx⟩)
  refine ⟨ω, hω.mono fun x ⟨h2, h3, h4⟩ => ?_⟩
  have x0 := right_ne_zero_of_mul h2
  have k : |d * x⁻¹| = |d⁻¹ * x|⁻¹ := by rw [← abs_inv, mul_inv, inv_inv]
  obtain ⟨h5, h6⟩ := (Laws.realWith E).pow_recip (.realWith E) h3
  exact ⟨x0, k ▸ h5, by rw [h4, k, h6, inv_inv]⟩
theorem PowerIdentities.real : PowerIdentities Interp.real PowerExt.real := PowerIdentities.realWith Interp.real.ext
theorem PowerIdentities.complex : PowerIdentities Interp.complex PowerExt.complex := PowerIdentities.complexWith Interp.complex.ext

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- The factor of a rule with a whole part `k` taken out of the exponent `m`. -/
theorem Laws.whole_part_recip (L : Laws I P) {d x m : 𝕜} (j : ℤ) (d0 : d ≠ 0) (x0 : x ≠ 0) (h1 : P.powDefined (d * x) m)
    (h2 : P.powDefined x⁻¹ m) :
    (P.powDefined (d * x) (m + -1 * j) ∧ P.powDefined x⁻¹ (m + -1 * j)) ∧
      d ^ j * P.pow (d * x) (m + -1 * j) * P.pow x⁻¹ (m + -1 * j) = P.pow (d * x) m * P.pow x⁻¹ m := by
  obtain ⟨k1, k2⟩ := L.shift (e := m + -1 * j) 1 (-j) h1 rfl (by push_cast; ring) rfl
  obtain ⟨k3, k4⟩ := L.shift (e := m + -1 * j) 1 (-j) h2 rfl (by push_cast; ring) rfl
  refine ⟨⟨k1, k3⟩, ?_⟩
  rw [k2, k4]
  have := zpow_ne_zero j x0
  have := zpow_ne_zero j d0
  simp only [zpow_one, zpow_neg, mul_zpow, inv_zpow]
  field_simp
end

end OSR.Toolkit
