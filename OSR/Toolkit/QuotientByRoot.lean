module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section

/-!
# Substitution of `x / D^(1/n)`

For `D = a + b x^n` and `y = x / D^(1/n)`, `1 - b y^n = a/D` and `y' = a / (D^(1/n) D)`.  The same for two radicands with
`D₁ D₂ = a₁ a₂ + b₁ b₂ x^(2 n)`.  The factor `(a/D)^s D^s` is constant near each point where `a/D` is off the branch cut.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `y = x / D^(1/z)` for `D = a + b x^z`: `1 - b y^z = a/D` and `y' = a / (D^(1/z) D)`. -/
theorem InterpretationLaws.over_root (L : InterpretationLaws I P) {a b v : 𝕜} {z : ℤ} (z0 : z ≠ 0) (hv : v ≠ 0 ∨ 0 ≤ z)
    (h : P.powDefined (a + b * v ^ z) (z : 𝕜)⁻¹) :
    a + b * v ^ z ≠ 0 ∧ P.pow (a + b * v ^ z) (z : 𝕜)⁻¹ ≠ 0 ∧
      (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) ^ z = v ^ z * (a + b * v ^ z)⁻¹ ∧
      HasStrictDerivAt (fun w => w * (P.pow (a + b * w ^ z) (z : 𝕜)⁻¹)⁻¹)
        (a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹) v := by
  have D0 := L.pow.ne_zero _ _ h
  have R0 := L.alg.ne_zero _ _ h
  have zc : (z : 𝕜) ≠ 0 := Int.cast_ne_zero.2 z0
  have e := (L.alg.mul_int _ _ z h).2
  rw [inv_mul_cancel₀ zc, L.pow.pow_one] at e
  refine ⟨D0, R0, by rw [mul_zpow, inv_zpow, ← e], ?_⟩
  have h1 : HasStrictDerivAt (fun w : 𝕜 => a + b * w ^ z) (b * (z * v ^ (z - 1))) v :=
    ((hasStrictDerivAt_zpow z v hv).const_mul b).const_add a
  have h2 := (hasStrictDerivAt_id v).mul
    ((hasStrictDerivAt_inv R0).comp v ((L.pow.hasStrictDerivAt h).comp v h1))
  have h3 : P.pow (a + b * v ^ z) ((z : 𝕜)⁻¹ - 1) = P.pow (a + b * v ^ z) (z : 𝕜)⁻¹ * (a + b * v ^ z)⁻¹ := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := (z : 𝕜)⁻¹) (-1) D0 (by push_cast; ring), zpow_neg_one]
  have h4 : v * v ^ (z - 1) = v ^ z := by
    rcases eq_or_ne v 0 with rfl | v0
    · have : 0 < z := lt_of_le_of_ne (hv.resolve_left (by simp)) (Ne.symm z0)
      rw [zero_mul, zero_zpow _ z0]
    · rw [zpow_sub_one₀ v0]; field_simp
  refine h2.congr_deriv ?_
  simp only [h3, id, Function.comp, one_mul]
  generalize P.pow (a + b * v ^ z) (z : 𝕜)⁻¹ = R at *
  have h5 : a = (a + b * v ^ z) - b * (v * v ^ (z - 1)) := by rw [h4]; ring
  generalize a + b * v ^ z = D at *
  rw [h5]
  field_simp
  ring

/-- `D^p = D^s D^(-(m + 1)/z)` for `s = p + (m + 1)/z`. -/
theorem InterpretationLaws.pow_eq_shifted_pow_div_root_zpow (L : InterpretationLaws I P) {D p s : 𝕜} {z j : ℤ} (h : P.powDefined D p)
    (h1 : P.powDefined D (z : 𝕜)⁻¹) (hs : s = p + (j : 𝕜) * (z : 𝕜)⁻¹) :
    P.powDefined D s ∧ P.pow D p = P.pow D s * (P.pow D (z : 𝕜)⁻¹ ^ j)⁻¹ := by
  obtain ⟨a1, a2⟩ := L.alg.mul_int _ _ j h1
  obtain ⟨b1, b2⟩ := L.alg.add _ _ _ h a1
  have e : p + (z : 𝕜)⁻¹ * j = s := by rw [hs]; ring
  rw [e] at b1 b2
  exact ⟨b1, by rw [b2, a2, mul_inv_cancel_right₀ (zpow_ne_zero _ (L.alg.ne_zero _ _ h1))]⟩


/-- The integrand after `y = x / D^(1/z)`: with `W = (a/D)^s`, `S = D^s`, and `s = p + (j + 1)/z`,
`x^j D^p = (W S) (y^j / (1 - b y^z)^(s + 1)) y'`. -/
theorem InterpretationLaws.over_root_integrand (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P)
    {a b v p s : 𝕜} {z j : ℤ} (z0 : z ≠ 0) (a0 : a ≠ 0) (hv : v ≠ 0 ∨ 0 ≤ z)
    (h : P.powDefined (a + b * v ^ z) p) (h1 : P.powDefined (a + b * v ^ z) (z : 𝕜)⁻¹)
    (hs : s = p + ((j + 1 : ℤ) : 𝕜) * (z : 𝕜)⁻¹) (ha : (∃ k : ℤ, s = k) ∨ I.lt 0 a) :
    let R := P.pow (a + b * v ^ z) (z : 𝕜)⁻¹
    let D := a + b * v ^ z
    P.powDefined a s ∧ P.powDefined (a * D⁻¹) s ∧ P.powDefined D s ∧
      P.pow (a * D⁻¹) s * P.pow D s = P.pow a s ∧
      1 + -1 * b * (v * R⁻¹) ^ z = a * D⁻¹ ∧
      P.powDefined (a * D⁻¹) (s + 1) ∧ P.pow (a * D⁻¹) (s + 1) ≠ 0 ∧
      v ^ j * P.pow D p =
        P.pow a s * ((v * R⁻¹) ^ j * (P.pow (a * D⁻¹) (s + 1))⁻¹ * (a * R⁻¹ * D⁻¹)) := by
  intro R D
  obtain ⟨D0, R0, e1, -⟩ := L.over_root z0 hv h1
  obtain ⟨s1, s2⟩ := L.pow_eq_shifted_pow_div_root_zpow h h1 hs
  have S0 := L.alg.ne_zero _ _ s1
  have i0 := L.alg.mul_int _ _ (-1) s1
  rw [Int.cast_neg, Int.cast_one, mul_neg_one, zpow_neg_one] at i0
  obtain ⟨i1, i2⟩ := J.inv _ _ i0.1
  rw [neg_neg, i0.2] at i2
  rw [neg_neg] at i1
  have w1 := O.scale_mul a _ s ha a0 i1
  obtain ⟨w2, -, w3⟩ := O.scale a _ s ha w1
  rw [i2] at w3
  have aD : a * D⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero D0)
  have w4 : P.powDefined (a * D⁻¹) (s + 1) := L.pow.defined_of_eq_add_int 1 w1 (by push_cast; ring)
  have w5 : P.pow (a * D⁻¹) (s + 1) = P.pow (a * D⁻¹) s * (a * D⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := s) 1 aD (by push_cast; ring), zpow_one]
  refine ⟨w2, w1, s1, by rw [w3, inv_mul_cancel_right₀ S0], ?_, w4, L.alg.ne_zero _ _ w4, ?_⟩
  · rw [show -1 * b * (v * R⁻¹) ^ z = -(b * (v * R⁻¹) ^ z) by ring, e1, eq_mul_inv_iff_mul_eq₀ D0]
    change (1 + -(b * (v ^ z * (a + b * v ^ z)⁻¹))) * (a + b * v ^ z) = a
    field_simp
    ring
  · have A0 := L.alg.ne_zero _ _ w2
    rw [w5, w3, s2, mul_zpow, inv_zpow, zpow_add_one₀ R0]
    have Rj : R ^ j ≠ 0 := zpow_ne_zero _ R0
    have D1 : D ≠ 0 := D0
    have R1 : R ≠ 0 := R0
    change _ * (P.pow D s * _) = _
    generalize P.pow D s = S at *
    generalize P.pow a s = A at *
    change _ * (S * (R ^ j * R)⁻¹) = _
    clear_value R D
    field_simp
end

/-- The cuts are thin if they are where `c` holds, and if nothing near a point where the integrand has values lies
on them where it doesn't. -/
theorem branchCutsAreThin_of_condition_near {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr} (c : Condition)
    (h : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" (c :: cs) F es)
    (h0 : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      ¬ConditionHolds (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c → ∀ v : ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F → ∀ e ∈ es,
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∧
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∈
          Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es := by
  have L := InterpretationLaws.complexWithHeads E
  intro env hcs t hF
  by_cases hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c
  · exact h env (List.forall_mem_cons.2 ⟨hc, hcs⟩) t hF
  · have h1 := h0 env (L.allConditionsHold_of_conditions_with_heads hcs) (fun h => hc ((L.conditionHoldsWithPowers_iff_conditionHolds env c).2 h))
    exact (hF.eventually_nhds.mono fun s hs => hs.mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_complex F es).2 ⟨hv, fun e he =>
        have h2 := h1 v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) e he
        ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h2.1, by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; exact h2.2⟩⟩).frequently

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The integrand after `y = x / D^(1/z)` with any factor `W ≠ 0`: `1 - b y^z = a/D`, and for `s = p + (j + 1)/z`
`x^j D^p = (W D^s) (y^j / ((1 - b y^z) W)) y'`. -/
theorem InterpretationLaws.over_root_factor (L : InterpretationLaws I P) {a b v p s W : 𝕜} {z j : ℤ} (z0 : z ≠ 0) (a0 : a ≠ 0) (W0 : W ≠ 0)
    (hv : v ≠ 0 ∨ 0 ≤ z) (h : P.powDefined (a + b * v ^ z) p) (h1 : P.powDefined (a + b * v ^ z) (z : 𝕜)⁻¹)
    (hs : s = p + ((j + 1 : ℤ) : 𝕜) * (z : 𝕜)⁻¹) :
    P.powDefined (a + b * v ^ z) s ∧
      1 + -1 * b * (v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) ^ z = a * (a + b * v ^ z)⁻¹ ∧
      v ^ j * P.pow (a + b * v ^ z) p = W * P.pow (a + b * v ^ z) s *
        ((v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹) ^ j * (a * (a + b * v ^ z)⁻¹ * W)⁻¹ *
          (a * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹ * (a + b * v ^ z)⁻¹)) := by
  obtain ⟨D0, R0, e1, -⟩ := L.over_root z0 hv h1
  obtain ⟨s1, s2⟩ := L.pow_eq_shifted_pow_div_root_zpow h h1 hs
  refine ⟨s1, ?_, ?_⟩
  · rw [mul_assoc, e1, eq_mul_inv_iff_mul_eq₀ D0]
    generalize v ^ z = X at *
    field_simp
    ring
  · rw [s2, mul_zpow, inv_zpow, zpow_add_one₀ R0]
    have Rj := zpow_ne_zero j R0
    generalize P.pow (a + b * v ^ z) s = S at *
    generalize P.pow (a + b * v ^ z) (z : 𝕜)⁻¹ = R at *
    generalize a + b * v ^ z = D at *
    field_simp
end

/-- `(a/D)^s D^s` is constant near a point where `a/D` stays off the cut. -/
theorem exists_eventually_div_pow_mul_pow_eq_complex (E : HeadInterpretation ℂ) {D : ℂ → ℂ} {a s t : ℂ} (hD : ContinuousAt D t)
    (h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (D v) s ∧ a * (D v)⁻¹ ∈ Complex.slitPlane) :
    ∃ C : ℂ, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (a * (D v)⁻¹) s ∧
      (PowerExtension.complexWithHeads E).pow (a * (D v)⁻¹) s ≠ 0 ∧
      (PowerExtension.complexWithHeads E).pow (a * (D v)⁻¹) s * (PowerExtension.complexWithHeads E).pow (D v) s = C := by
  have L := InterpretationLaws.complexWithHeads E
  have a0 : a ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h.self_of_nhds.2)
  have k : ∀ w : ℂ, (a * w⁻¹)⁻¹ = a⁻¹ * w := fun w => by rw [mul_inv, inv_inv]
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E (u := D) (v := fun v => a⁻¹ * D v) (c := a) (m := s) (x := t)
    (by fun_prop) a0 (h.mono fun v hv => ⟨by field_simp, hv.1, k (D v) ▸ reciprocal_mem_slitPlane hv.2⟩)
  refine ⟨ω, hω.mono fun v ⟨_, h2, h3⟩ => ?_⟩
  obtain ⟨h5, h6⟩ := L.pow_reciprocal (.complexWithHeads E) h2
  have k' : (a⁻¹ * D v)⁻¹ = a * (D v)⁻¹ := by rw [mul_inv, inv_inv]
  rw [k'] at h5 h6
  have h7 := L.alg.ne_zero _ _ h2
  exact ⟨h5, L.alg.ne_zero _ _ h5, by rw [h6, h3, mul_left_comm, inv_mul_cancel₀ h7, mul_one]⟩

/-- `|a/D|^s D^s = |a|^s` over ℝ for `D > 0`. -/
theorem abs_div_pow_mul_pow_real (E : HeadInterpretation ℝ) {D a s : ℝ} (a0 : a ≠ 0) (hD : 0 < D) :
    (PowerExtension.realWithHeads E).powDefined |a * D⁻¹| s ∧ (PowerExtension.realWithHeads E).pow |a * D⁻¹| s ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow |a * D⁻¹| s * (PowerExtension.realWithHeads E).pow D s = |a| ^ s := by
  have h1 : 0 < |a * D⁻¹| := abs_pos.2 (mul_ne_zero a0 (inv_ne_zero hD.ne'))
  refine ⟨.inl h1, (Real.rpow_pos_of_pos h1 _).ne', ?_⟩
  change |a * D⁻¹| ^ s * D ^ s = _
  rw [← Real.mul_rpow h1.le hD.le, abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_cancel_right₀ hD.ne']

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(a/D)^s D^s = a^s` for an integer `s` or `a > 0`. -/
theorem InterpretationLaws.div_pow_mul_pow_eq (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) {a D s : 𝕜}
    (ha : (∃ k : ℤ, s = k) ∨ I.lt 0 a) (a0 : a ≠ 0) (h : P.powDefined D s) :
    P.powDefined a s ∧ P.powDefined (a * D⁻¹) s ∧ P.pow (a * D⁻¹) s ≠ 0 ∧
      P.pow (a * D⁻¹) s * P.pow D s = P.pow a s := by
  have S0 := L.alg.ne_zero _ _ h
  have i0 := L.alg.mul_int _ _ (-1) h
  rw [Int.cast_neg, Int.cast_one, mul_neg_one, zpow_neg_one] at i0
  obtain ⟨i1, i2⟩ := J.inv _ _ i0.1
  rw [neg_neg, i0.2] at i2
  rw [neg_neg] at i1
  have w1 := O.scale_mul a _ s ha a0 i1
  obtain ⟨w2, -, w3⟩ := O.scale a _ s ha w1
  rw [i2] at w3
  exact ⟨w2, w1, L.alg.ne_zero _ _ w1, by rw [w3, inv_mul_cancel_right₀ S0]⟩

/-- `y = x / (D₁ D₂)^(1/z)` for `Dᵢ = aᵢ + bᵢ x^n` with `a₂ b₁ + a₁ b₂ = 0` and `z = 2 n`:
`1 - b₁ b₂ y^z = a₁ a₂ / (D₁ D₂)`. -/
theorem InterpretationLaws.over_root_pair (L : InterpretationLaws I P) {a₁ b₁ a₂ b₂ v n : 𝕜} {z : ℤ} (hz : 2 * n = z) (n0 : n ≠ 0)
    (hab : a₂ * b₁ + a₁ * b₂ = 0) (hn : P.powDefined v n)
    (h₁ : P.powDefined (a₁ + b₁ * P.pow v n) (z : 𝕜)⁻¹) (h₂ : P.powDefined (a₂ + b₂ * P.pow v n) (z : 𝕜)⁻¹) :
    let R := P.pow (a₁ + b₁ * P.pow v n) (z : 𝕜)⁻¹ * P.pow (a₂ + b₂ * P.pow v n) (z : 𝕜)⁻¹
    let D := (a₁ + b₁ * P.pow v n) * (a₂ + b₂ * P.pow v n)
    D ≠ 0 ∧ R ≠ 0 ∧ 1 + -1 * b₁ * b₂ * (v * R⁻¹) ^ z = a₁ * a₂ * D⁻¹ ∧
      HasStrictDerivAt (fun w => w * (P.pow (a₁ + b₁ * P.pow w n) (z : 𝕜)⁻¹ *
        P.pow (a₂ + b₂ * P.pow w n) (z : 𝕜)⁻¹)⁻¹) (a₁ * a₂ * R⁻¹ * D⁻¹) v := by
  intro R D
  have v0 := L.pow.ne_zero _ _ hn
  have D₁0 := L.pow.ne_zero _ _ h₁
  have D₂0 := L.pow.ne_zero _ _ h₂
  have R₁0 := L.alg.ne_zero _ _ h₁
  have R₂0 := L.alg.ne_zero _ _ h₂
  have zc : (z : 𝕜) ≠ 0 := hz ▸ mul_ne_zero two_ne_zero n0
  have hX : v ^ z = P.pow v n ^ 2 := by
    have := (L.alg.mul_int _ _ 2 hn).2
    rw [Int.cast_ofNat, mul_comm, hz, L.pow.pow_int] at this
    exact_mod_cast this
  have e : ∀ {u r : 𝕜}, u ≠ 0 → P.pow u (r - 1) = P.pow u r * u⁻¹ := fun {u r} hu => by
    rw [L.pow.pow_eq_pow_mul_zpow (p := r) (-1) hu (by push_cast; ring), zpow_neg_one]
  have hR : ∀ {u : 𝕜}, P.powDefined u (z : 𝕜)⁻¹ → P.pow u (z : 𝕜)⁻¹ ^ z = u := fun {u} hr => by
    have := (L.alg.mul_int _ _ z hr).2
    rwa [inv_mul_cancel₀ zc, L.pow.pow_one, eq_comm] at this
  have d₁ := (L.pow.hasStrictDerivAt h₁).comp v (((L.pow.hasStrictDerivAt hn).const_mul b₁).const_add a₁)
  have d₂ := (L.pow.hasStrictDerivAt h₂).comp v (((L.pow.hasStrictDerivAt hn).const_mul b₂).const_add a₂)
  refine ⟨mul_ne_zero D₁0 D₂0, mul_ne_zero R₁0 R₂0, ?_, ((hasStrictDerivAt_id v).mul
    ((hasStrictDerivAt_inv (mul_ne_zero R₁0 R₂0)).comp v (d₁.mul d₂))).congr_deriv ?_⟩
  · rw [mul_zpow, inv_zpow, mul_zpow, hR h₁, hR h₂, hX, eq_mul_inv_iff_mul_eq₀ (mul_ne_zero D₁0 D₂0)]
    have hd : D = a₁ * a₂ + b₁ * b₂ * P.pow v n ^ 2 := by linear_combination (P.pow v n) * hab
    change (1 + -1 * b₁ * b₂ * (P.pow v n ^ 2 * D⁻¹)) * D = _
    have D0 : D ≠ 0 := mul_ne_zero D₁0 D₂0
    rw [add_mul, one_mul, mul_assoc, mul_assoc, inv_mul_cancel_right₀ D0, hd]
    ring
  · simp only [Function.comp, id, Pi.mul_apply, R, D]
    rw [e v0, e D₁0, e D₂0, ← hz]
    have hd : b₁ * (a₂ + b₂ * P.pow v n) + b₂ * (a₁ + b₁ * P.pow v n) = 2 * b₁ * b₂ * P.pow v n := by
      linear_combination hab
    have hd' : (a₁ + b₁ * P.pow v n) * (a₂ + b₂ * P.pow v n) - b₁ * b₂ * P.pow v n ^ 2 = a₁ * a₂ := by
      linear_combination (P.pow v n) * hab
    rw [← hd']
    generalize P.pow (a₁ + b₁ * P.pow v n) (2 * n)⁻¹ = R₁ at *
    generalize P.pow (a₂ + b₂ * P.pow v n) (2 * n)⁻¹ = R₂ at *
    generalize P.pow v n = X at *
    generalize a₁ + b₁ * X = D₁ at *
    generalize a₂ + b₂ * X = D₂ at *
    clear_value R D
    field_simp
    linear_combination (-X * (R₁ * R₂)⁻¹) * hd

/-- The integrand after that substitution, with any factor `W ≠ 0`: for `s = p + (j + 1)/z`
`x^j D₁^p D₂^p = (W D₁^s D₂^s) (y^j / ((a₁ a₂ / (D₁ D₂)) W)) y'`. -/
theorem InterpretationLaws.over_root_pair_factor (L : InterpretationLaws I P) {D₁ D₂ a v p s W : 𝕜} {z j : ℤ} (a0 : a ≠ 0) (W0 : W ≠ 0)
    (h₁ : P.powDefined D₁ p) (h₂ : P.powDefined D₂ p) (r₁ : P.powDefined D₁ (z : 𝕜)⁻¹)
    (r₂ : P.powDefined D₂ (z : 𝕜)⁻¹) (hs : s = p + ((j + 1 : ℤ) : 𝕜) * (z : 𝕜)⁻¹) :
    P.powDefined D₁ s ∧ P.powDefined D₂ s ∧ v ^ j * P.pow D₁ p * P.pow D₂ p =
      W * (P.pow D₁ s * P.pow D₂ s) * ((v * (P.pow D₁ (z : 𝕜)⁻¹ * P.pow D₂ (z : 𝕜)⁻¹)⁻¹) ^ j *
        (a * (D₁ * D₂)⁻¹ * W)⁻¹ * (a * (P.pow D₁ (z : 𝕜)⁻¹ * P.pow D₂ (z : 𝕜)⁻¹)⁻¹ * (D₁ * D₂)⁻¹)) := by
  obtain ⟨s1, s2⟩ := L.pow_eq_shifted_pow_div_root_zpow h₁ r₁ hs
  obtain ⟨t1, t2⟩ := L.pow_eq_shifted_pow_div_root_zpow h₂ r₂ hs
  refine ⟨s1, t1, ?_⟩
  have D₁0 := L.pow.ne_zero _ _ h₁
  have D₂0 := L.pow.ne_zero _ _ h₂
  have R₁0 := L.alg.ne_zero _ _ r₁
  have R₂0 := L.alg.ne_zero _ _ r₂
  rw [s2, t2, mul_zpow, inv_zpow, mul_zpow, zpow_add_one₀ R₁0, zpow_add_one₀ R₂0]
  have R₁j := zpow_ne_zero j R₁0
  have R₂j := zpow_ne_zero j R₂0
  field_simp
end

/-- `(a₁/D₁)^s (a₂/D₂)^s = (a₁ a₂ / (D₁ D₂))^s` off the cuts for `Dᵢ/aᵢ = 1 ± ζ`. -/
theorem conjugate_ratio_complex (E : HeadInterpretation ℂ) {a₁ a₂ D₁ D₂ s : ℂ} (h : D₁ * a₂ + D₂ * a₁ = 2 * a₁ * a₂)
    (h₁ : a₁ * D₁⁻¹ ∈ Complex.slitPlane) (h₂ : a₂ * D₂⁻¹ ∈ Complex.slitPlane) :
    (PowerExtension.complexWithHeads E).powDefined (a₁ * a₂ * (D₁ * D₂)⁻¹) s ∧
      (PowerExtension.complexWithHeads E).pow (a₁ * a₂ * (D₁ * D₂)⁻¹) s =
        (PowerExtension.complexWithHeads E).pow (a₁ * D₁⁻¹) s * (PowerExtension.complexWithHeads E).pow (a₂ * D₂⁻¹) s := by
  have L := InterpretationLaws.complexWithHeads E
  have a₁0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h₁)
  have a₂0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h₂)
  have k : ∀ a w : ℂ, (a * w⁻¹)⁻¹ = a⁻¹ * w := fun a w => by rw [mul_inv, inv_inv]
  have g₁ : (PowerExtension.complexWithHeads E).powDefined (a₁⁻¹ * D₁) s := .inl (k a₁ D₁ ▸ reciprocal_mem_slitPlane h₁)
  have g₂ : (PowerExtension.complexWithHeads E).powDefined (a₂⁻¹ * D₂) s := .inl (k a₂ D₂ ▸ reciprocal_mem_slitPlane h₂)
  obtain ⟨c1, c2⟩ := (InterpretationLawsNearPoint.complexWithHeads E).conj (a₁⁻¹ * D₁) (a₂⁻¹ * D₂) 1 1 s
    (.inr ⟨(show (FieldInterpretation.complex.withHeadInterpretation E).lt 0 1 from by simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]), (show (FieldInterpretation.complex.withHeadInterpretation E).lt 0 1 from by simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex])⟩) (by field_simp; linear_combination h)
  have g := c1.2 ⟨g₁, g₂⟩
  have e := c2 g
  obtain ⟨p1, p2⟩ := L.pow_reciprocal (.complexWithHeads E) g
  have q1 := (L.pow_reciprocal (.complexWithHeads E) g₁).2
  have q2 := (L.pow_reciprocal (.complexWithHeads E) g₂).2
  have k' : ∀ a w : ℂ, (a⁻¹ * w)⁻¹ = a * w⁻¹ := fun a w => by rw [mul_inv, inv_inv]
  rw [mul_inv, k', k', show a₁ * D₁⁻¹ * (a₂ * D₂⁻¹) = a₁ * a₂ * (D₁ * D₂)⁻¹ by rw [mul_inv]; ring] at p1 p2
  rw [k'] at q1 q2
  exact ⟨p1, by rw [p2, e, q1, q2, mul_inv]⟩

/-- `termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf` for two cuts. -/
theorem termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair (E : HeadInterpretation ℂ) (F e₁ e₂ : Expr) (ρ : String → ℂ)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ (undefinedOnBranchCutsOf F [e₁, e₂])) :
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ F ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e₁ ∈ Complex.slitPlane ∧
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ e₂ ∈ Complex.slitPlane := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F [e₁, e₂]).1 h
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e₁ (by simp)).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e₂ (by simp)).2⟩

end OSR.Toolkit
