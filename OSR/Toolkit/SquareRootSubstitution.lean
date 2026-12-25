module

public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.Toolkit.ExponentialRules

@[expose] public section

/-!
# Substitution of a square root, or of a quotient by one

`InterpretationLaws.eventually_hasStrictDerivAt_root_linear` is for `y = √(α + β x)`, `InterpretationLaws.hasStrictDerivAt_div_root` for `y = N/√D`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `y = √u` for `u = α + β v`, where `u^q` has a value for an exponent `q` that is no integer:
`u = y^2`, `y' = β / (2 y)`, and `y^(2 q + 1) = u^q y`. -/
theorem InterpretationLaws.eventually_hasStrictDerivAt_root_linear {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) {α β q t : 𝕜} (hq : ¬∃ k : ℤ, q = k) (β0 : β ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined (α + β * v) q) :
    ∀ᶠ v in 𝓝 t, I.rootDefined (α + β * v) 2 ∧ I.root (α + β * v) 2 ≠ 0 ∧ I.root (α + β * v) 2 ^ 2 = α + β * v ∧
      HasStrictDerivAt (fun w => I.root (α + β * w) 2) (β * 2⁻¹ * (I.root (α + β * v) 2)⁻¹) v ∧
      P.powDefined (I.root (α + β * v) 2) (2 * q + 1) ∧
      P.pow (I.root (α + β * v) 2) (2 * q + 1) = P.pow (α + β * v) q * I.root (α + β * v) 2 := by
  have h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (α + β * v) 2 ∧ α + β * v ≠ 0 := h.mono fun v hv =>
    ⟨L.root_of_half _ 2⁻¹ 1 (T _ hv hq) (by norm_num), L.pow.ne_zero _ _ hv⟩
  filter_upwards [h1.eventually_nhds, h1] with v hv ⟨r, u0⟩
  obtain ⟨p1, p2⟩ := R.root_pow_two_mul_add_one L (p := q) r u0 rfl
  have hd : HasStrictDerivAt (fun w => α + β * w) β v :=
    (((hasStrictDerivAt_id v).const_mul β).const_add α).congr_deriv (by simp)
  exact ⟨r, L.root_ne_zero r u0, Q.sq _ r, hasStrictDerivAt_root_of_eventually_defined Q hv hd β0, p1, p2⟩

/-- A factor `s` leaves an integer power: `(s u)^i = s^i u^i`. -/
theorem InterpretationLaws.scaled_pow_eq_zpow_mul_pow {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {s u U : 𝕜} {i : ℤ}
    (h : P.powDefined u i) (s0 : s ≠ 0) (e : U = s * u) :
    P.powDefined U i ∧ P.pow U i = s ^ i * P.pow u i := by
  subst e
  exact ⟨L.pow.int_defined _ _ (mul_ne_zero s0 (L.pow.ne_zero _ _ h)), by
    rw [L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩

/-- The strict derivative of `N/√D`. -/
theorem InterpretationLaws.hasStrictDerivAt_div_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    {N D : 𝕜 → 𝕜} {N' D' v : 𝕜} (hN : HasStrictDerivAt N N' v) (hD : HasStrictDerivAt D D' v)
    (r : I.rootDefined (D v) 2) (r0 : I.root (D v) 2 ≠ 0) :
    HasStrictDerivAt (fun w => N w * (I.root (D w) 2)⁻¹)
      ((N' * D v - N v * D' * 2⁻¹) * (I.root (D v) 2 ^ 3)⁻¹) v := by
  have sq := Q.sq _ r
  have u0 : D v ≠ 0 := fun h => r0 (by have := sq; rw [h] at this; rw [h]; exact pow_eq_zero_iff two_ne_zero |>.1 this)
  have h1 : ∀ᶠ u in 𝓝 (D v), I.rootDefined u 2 ∧ u ≠ 0 :=
    (L.pow.defined_nhds _ 2⁻¹ (L.root_pow _ _ r u0)).mono fun u hu =>
      ⟨L.root_of_half _ 2⁻¹ 1 hu (by norm_num), L.pow.ne_zero _ _ hu⟩
  have h2 : HasStrictDerivAt (fun u => I.root u 2) (2⁻¹ * (I.root (D v) 2)⁻¹) (D v) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => 2⁻¹ * (I.root u 2)⁻¹)
      (h1.mono fun u hu => Q.deriv u hu.1 hu.2)
      (continuousAt_const.mul ((Q.deriv _ r u0).continuousAt.inv₀ r0))
  refine (hN.fun_mul ((hasStrictDerivAt_inv r0).comp v (h2.comp v hD))).congr_deriv ?_
  simp only [Function.comp]
  generalize I.root (D v) 2 = R at sq r0 ⊢
  rw [← sq]
  field_simp
  ring

end OSR.Toolkit
