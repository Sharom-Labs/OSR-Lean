module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalFactor
import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section

/-!
# Substitutions with a factor that is constant only near each point

* `InterpretationLaws.substitution_holds_with_locally_constant_factor`: a substitution with a factor that is constant only near each point, such as (u x)^m/(v x)^m;
* `holdsForAllExponentsWithHeads_substitution_off_branch_cuts`, `termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf`: the same over ℂ, with the branch cut of one expression left out;
* `exists_eventually_pow_eq_const_mul_pow_complex`, `exists_eventually_pow_eq_const_mul_abs_pow_real`: the quotient of the powers of two multiples of each other is constant near each point;
* `InterpretationLaws.pow_reciprocal`, `InterpretationLaws.pow_scaled_reciprocal`: powers of 1/x and of d/x;
* `exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex`, `exists_eventually_scaled_pow_eq_const_mul_reciprocal_real`: (e x)^m (d/x)^m is constant near each point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- **A substitution with a factor that is constant only near each point.**  `F'` is the integrand `F`, possibly with
points left out; `Q` says what is known away from them. -/
theorem InterpretationLaws.substitution_holds_with_locally_constant_factor (L : InterpretationLaws I P) {F F' κe H g : Expr} {n : String} {cs : List Condition} (Q : (String → 𝕜) → Prop)
    (hn : n ≠ "x" ∧ (κe.varList.all fun k => decide (k ≠ n)) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ F ∧ Q ρ) (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ F)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F ∧ Q (Function.update env "x" v)) →
      ∃ (C : 𝕜) (y' : 𝕜 → 𝕜), ∀ᶠ v in 𝓝 t,
        (TermIsDefined I P (Function.update env "x" v) g ∧
          HasStrictDerivAt (fun w => exprValue I P (Function.update env "x" w) g) (y' v) v ∧ y' v ≠ 0) ∧
        (TermIsDefined I P (Function.update env "x" v) κe ∧ exprValue I P (Function.update env "x" v) κe = C) ∧
        TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" v) g)) H ∧
        exprValue I P (Function.update env "x" v) F =
          C * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" v) g)) H * y' v)) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul κe (.var n)) [(n, H)] [(n, g)] := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor hn.1 fun env hc =>
    ⟨fun v => exprValue I P (Function.update env "x" v) κe, fun v => exprValue I P (Function.update env "x" v) g, fun t ht => ?_⟩
  obtain ⟨C, y', hy⟩ := h env (L.allConditionsHold_of_conditions hc) t (ht.mono fun v hv => hF' _ hv)
  refine ⟨hy.mono fun v hv => hv.2.1.2.trans hy.self_of_nhds.2.1.2.symm, ?_⟩
  filter_upwards [hy] with v ⟨h1, h2, h3, h4⟩
  have r : ∀ E : String → 𝕜, AssignmentsAgreeExceptAt env E "x" n → E "x" = v → _ := fun E hE hx =>
    L.exprValue_congr_assignment (ρ := E) (ρ' := Function.update env "x" v) κe fun k hk => by
      by_cases k1 : k = "x"
      · subst k1; simp [hx]
      · rw [Function.update_of_ne k1]
        exact hE k k1 (of_decide_eq_true (List.all_eq_true.1 hn.2 k hk))
  refine ⟨⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h1.1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1⟩, fun E hE hx => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((r E hE hx).2.2 h2.1),
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (r E hE hx).1⟩, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h3, y' v, h1.2.1, h1.2.2, ?_⟩
  rw [hv, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h4, h2.2]

end

/-- `InterpretationLaws.substitution_holds_with_locally_constant_factor` for a rule over ℂ that leaves out the branch cuts of some expressions. -/
theorem holdsForAllExponentsWithHeads_substitution_off_branch_cuts {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions r.body (e :: es))
    (h : ∀ E : HeadInterpretation ℂ, SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedOnBranchCutsOf r.body (e :: es)) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact h E

/-- The integrand off the cut of one expression. -/
theorem termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf (E : HeadInterpretation ℂ) (F e : Expr) (ρ : String → ℂ)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ (undefinedOnBranchCutsOf F [e])) :
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ F ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e ∈ Complex.slitPlane := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F [e]).1 h
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e (by simp)).2⟩

/-- `u ^ m = ω w ^ m` near a point over ℂ, for `u = c w`, if `w` is off the branch cut. -/
theorem exists_eventually_pow_eq_const_mul_pow_complex (E : HeadInterpretation ℂ) {u v : ℂ → ℂ} {c m x : ℂ} (hv : ContinuousAt v x) (c0 : c ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, u y = c * v y ∧ (PowerExtension.complexWithHeads E).powDefined (u y) m ∧ v y ∈ Complex.slitPlane) :
    ∃ ω : ℂ, ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ (PowerExtension.complexWithHeads E).powDefined (v y) m ∧
      (PowerExtension.complexWithHeads E).pow (u y) m = ω * (PowerExtension.complexWithHeads E).pow (v y) m := by
  obtain ⟨ω, -, hω⟩ := (PowerOfProductSplitLaws.complex E).split (fun _ => hv) c0 (.inr c0) h
  refine ⟨ω, ?_⟩
  filter_upwards [hω, h] with y ⟨h1, h2⟩ h3
  exact ⟨Complex.slitPlane_ne_zero h3.2.2, h1, by simpa using h2 0⟩

/-- `u ^ m = ω |w| ^ m` near a point over ℝ, for `u = c w`. -/
theorem exists_eventually_pow_eq_const_mul_abs_pow_real (E : HeadInterpretation ℝ) {u v : ℝ → ℝ} {c m x : ℝ} (hv : ContinuousAt v x)
    (h : ∀ᶠ y in 𝓝 x, u y = c * v y ∧ (PowerExtension.realWithHeads E).powDefined (u y) m) :
    ∃ ω : ℝ, ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined |v y| m ∧
      (PowerExtension.realWithHeads E).pow (u y) m = ω * (PowerExtension.realWithHeads E).pow |v y| m := by
  have hu : ContinuousAt u x := (hv.const_mul c).congr (h.mono fun y h => h.1.symm)
  obtain ⟨s, hs⟩ := eventually_rpow_eq_const_mul_abs_rpow (p := m) hu h.self_of_nhds.2
  refine ⟨s * |c| ^ m, ?_⟩
  filter_upwards [h, hs] with y ⟨h1, _⟩ ⟨h3, h4⟩
  have v0 : v y ≠ 0 := fun h0 => h3 (by rw [h1, h0, mul_zero])
  refine ⟨v0, .inl (abs_pos.2 v0), ?_⟩
  change u y ^ m = s * |c| ^ m * |v y| ^ m
  rw [h4, h1, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A power of the reciprocal `1/x`. -/
theorem InterpretationLaws.pow_reciprocal (L : InterpretationLaws I P) (J : PowerIdentities I P) {x p : 𝕜} (h : P.powDefined x p) :
    P.powDefined x⁻¹ p ∧ P.pow x⁻¹ p = (P.pow x p)⁻¹ := by
  obtain ⟨h1, h2⟩ := J.inv _ _ (L.pow_neg_defined h)
  rw [neg_neg] at h1 h2
  exact ⟨h1, h2.trans (L.pow_neg h)⟩

/-- `(1/x) ^ q = x ^ n` for `q = -n`, as in the integrands of the rules. -/
theorem PowerIdentities.pow_reciprocal_neg (J : PowerIdentities I P) {x n q : 𝕜} (h : P.powDefined x n) (hq : q = -n) :
    P.powDefined x⁻¹ q ∧ P.pow x⁻¹ q = P.pow x n := hq ▸ J.inv _ _ h

/-- `(d / x) ^ p = d ^ p / x ^ p` for an integer `p` or for `d > 0`. -/
theorem InterpretationLaws.pow_scaled_reciprocal (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) {d x p : 𝕜}
    (d0 : d ≠ 0) (hd : (∃ k : ℤ, p = k) ∨ I.lt 0 d) (h : P.powDefined x p) :
    P.powDefined d p ∧ P.powDefined (d * x⁻¹) p ∧ P.pow (d * x⁻¹) p = P.pow d p * (P.pow x p)⁻¹ := by
  obtain ⟨h1, h2⟩ := L.pow_reciprocal J h
  have h3 := O.scale_mul _ _ _ hd d0 h1
  obtain ⟨h4, -, h5⟩ := O.scale _ _ _ hd h3
  exact ⟨h4, h3, by rw [h5, h2]⟩

/-- `y ^ (m + 2) = y ^ m y ^ 2`. -/
theorem InterpretationLaws.pow_add_two (L : InterpretationLaws I P) {y m : 𝕜} (h : P.powDefined y m) :
    P.powDefined y (m + 2) ∧ P.pow y (m + 2) = P.pow y m * y ^ 2 := by
  have := L.shift (e := m + 2) 1 2 h rfl (by push_cast; ring) rfl
  simpa using this

theorem hasStrictDerivAt_scaled_reciprocal (d : 𝕜) {x : 𝕜} (h : x ≠ 0) :
    HasStrictDerivAt (fun w => d * w⁻¹) (-d * (x ^ 2)⁻¹) x :=
  ((hasStrictDerivAt_inv h).const_mul d).congr_deriv (by ring)
end

/-- `(e x) ^ m (d / x) ^ m` is constant near a point over ℂ, if `d / x` is off the branch cut. -/
theorem exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex (E : HeadInterpretation ℂ) {e d m t : ℂ} (h : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (e * x) m ∧
      d * x⁻¹ ∈ Complex.slitPlane) :
    ∃ ω : ℂ, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ (PowerExtension.complexWithHeads E).powDefined (d * x⁻¹) m ∧
      (PowerExtension.complexWithHeads E).pow (e * x) m = ω * ((PowerExtension.complexWithHeads E).pow (d * x⁻¹) m)⁻¹ := by
  have L := InterpretationLaws.complexWithHeads E
  have h0 : ∀ x, d * x⁻¹ ∈ Complex.slitPlane → d ≠ 0 ∧ x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (Complex.slitPlane_ne_zero hx), fun h0 => right_ne_zero_of_mul (Complex.slitPlane_ne_zero hx) (by rw [h0, inv_zero])⟩
  obtain ⟨d0, t0⟩ := h0 _ h.self_of_nhds.2
  have e0 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h.self_of_nhds.1)
  have k : ∀ x : ℂ, (d * x⁻¹)⁻¹ = d⁻¹ * x := fun x => by rw [mul_inv, inv_inv]
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E (u := fun x => e * x) (v := fun x => d⁻¹ * x) (c := e * d) (m := m) (x := t)
    (by fun_prop) (mul_ne_zero e0 d0) (h.mono fun x hx => ⟨by field_simp, hx.1, k x ▸ reciprocal_mem_slitPlane hx.2⟩)
  refine ⟨ω, ?_⟩
  filter_upwards [h, hω] with x h1 ⟨h2, h3, h4⟩
  obtain ⟨h5, h6⟩ := L.pow_reciprocal (.complexWithHeads E) h3
  rw [← k, inv_inv] at h5 h6
  exact ⟨(h0 _ h1.2).2, h5, by rw [h4, ← k, h6, inv_inv]⟩

/-- `(e x) ^ m |d / x| ^ m` is constant near a point over ℝ. -/
theorem exists_eventually_scaled_pow_eq_const_mul_reciprocal_real (E : HeadInterpretation ℝ) {e d m t : ℝ} (d0 : d ≠ 0) (h : ∀ᶠ x in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (e * x) m) :
    ∃ ω : ℝ, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined |d * x⁻¹| m ∧
      (PowerExtension.realWithHeads E).pow (e * x) m = ω * ((PowerExtension.realWithHeads E).pow |d * x⁻¹| m)⁻¹ := by
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_abs_pow_real E (u := fun x => e * x) (v := fun x => d⁻¹ * x) (c := e * d) (m := m) (x := t)
    (by fun_prop) (h.mono fun x hx => ⟨by field_simp, hx⟩)
  refine ⟨ω, hω.mono fun x ⟨h2, h3, h4⟩ => ?_⟩
  have x0 := right_ne_zero_of_mul h2
  have k : |d * x⁻¹| = |d⁻¹ * x|⁻¹ := by rw [← abs_inv, mul_inv, inv_inv]
  obtain ⟨h5, h6⟩ := (InterpretationLaws.realWithHeads E).pow_reciprocal (.realWithHeads E) h3
  exact ⟨x0, k ▸ h5, by rw [h4, k, h6, inv_inv]⟩
theorem PowerIdentities.real : PowerIdentities FieldInterpretation.real PowerExtension.real := realWithHeads FieldInterpretation.real.ext
theorem PowerIdentities.complex : PowerIdentities FieldInterpretation.complex PowerExtension.complex := complexWithHeads FieldInterpretation.complex.ext

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- The factor of a rule with a whole part `k` taken out of the exponent `m`. -/
theorem InterpretationLaws.zpow_mul_scaled_pow_mul_inv_pow (L : InterpretationLaws I P) {d x m : 𝕜} (j : ℤ) (d0 : d ≠ 0) (x0 : x ≠ 0) (h1 : P.powDefined (d * x) m)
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
