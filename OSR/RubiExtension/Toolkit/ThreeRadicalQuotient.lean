module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootQuotient

@[expose] public section

/-!
# The third-kind moment of three quadratic radicals in the coordinate `x/√(a+b x²)`

With `U = a+b x²`, `V = c+d x²`, and `W = e+f x²`, the two radicands of the new integral are `μ V/U` and `ν W/U`
for constants `μ` and `ν` that are not 0. The factor in front has the constant square `ν/μ`, so it is constant near
each point where the roots don't jump.
-/

namespace OSR.RubiExtension.Toolkit

open OSR OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- What a substitution `y = x/√U` needs near a point: the derivative of `y`, the value of `y²`, a factor that is
constant there, and the integrand as the factor times the new integrand times `y'`. -/
theorem three_radical_quotient_moment (L : InterpretationLaws I P) (O : InterpretationLawsNearPoint I P)
    {a b c d e f μ ν t : K} {q₁ q₂ : K → K} (ha : a ≠ 0) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hq₁ : ∀ v, q₁ v = μ * (c + d * v ^ 2) * (a + b * v ^ 2)⁻¹)
    (hq₂ : ∀ v, q₂ v = ν * (e + f * v ^ 2) * (a + b * v ^ 2)⁻¹)
    (h : ∀ᶠ v in 𝓝 t, (I.rootDefined (a + b * v ^ 2) 2 ∧ I.rootDefined (c + d * v ^ 2) 2 ∧
      I.rootDefined (e + f * v ^ 2) 2) ∧
      I.root (a + b * v ^ 2) 2 * I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2 ≠ 0 ∧
      I.rootDefined (q₁ v) 2 ∧ I.rootDefined (q₂ v) 2) :
    let κ := fun v => I.root (c + d * v ^ 2) 2 * I.root (q₂ v) 2 * (I.root (e + f * v ^ 2) 2 * I.root (q₁ v) 2)⁻¹
    let y := fun v => v * (I.root (a + b * v ^ 2) 2)⁻¹
    let y' := fun v => a * ((a + b * v ^ 2) * I.root (a + b * v ^ 2) 2)⁻¹
    ∀ᶠ v in 𝓝 t, (HasStrictDerivAt y (y' v) v ∧ y' v ≠ 0) ∧ κ v = κ t ∧
      a + b * v ^ 2 ≠ 0 ∧ y v ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ ∧
      (I.root (q₁ v) 2 ≠ 0 ∧ I.root (q₂ v) 2 ≠ 0) ∧
      v ^ 2 * (I.root (a + b * v ^ 2) 2 * I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2)⁻¹ =
        μ * κ t * (y v ^ 2 * ((1 - b * y v ^ 2) * I.root (q₁ v) 2 * I.root (q₂ v) 2)⁻¹ * y' v) := by
  intro κ y y'
  have root_ne {u : K} (hu : I.rootDefined u 2) (h0 : I.root u 2 ≠ 0) : u ≠ 0 := fun z =>
    h0 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hu).trans z))
  have hA : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v ∧
      I.rootDefined (a + b * v ^ 2) 2 ∧ a + b * v ^ 2 ≠ 0 :=
    O.eventually_quadratic_radicand_ne_zero (h.mono fun v h => h.1.1) ha
  have near (α β : K) (g : ∀ᶠ v in 𝓝 t, I.rootDefined (α + β * v ^ 2) 2 ∧ α + β * v ^ 2 ≠ 0) :
      ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => α + β * v ^ 2) (β * (2 * v)) v ∧
        I.rootDefined (α + β * v ^ 2) 2 ∧ α + β * v ^ 2 ≠ 0 := g.mono fun v hv =>
    ⟨(((hasStrictDerivAt_pow 2 v).const_mul β).const_add α).congr_deriv (by simp), hv⟩
  have hC := near c d (h.mono fun v h => ⟨h.1.2.1, root_ne h.1.2.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h.2.1))⟩)
  have hE := near e f (h.mono fun v h => ⟨h.1.2.2, root_ne h.1.2.2 (right_ne_zero_of_mul h.2.1)⟩)
  have q1 : ∀ᶠ v in 𝓝 t, I.rootDefined (q₁ v) 2 ∧ q₁ v ≠ 0 := by
    filter_upwards [h, hA, hC] with v h hA hC
    exact ⟨h.2.2.1, hq₁ v ▸ mul_ne_zero (mul_ne_zero hμ hC.2.2) (inv_ne_zero hA.2.2)⟩
  have q2 : ∀ᶠ v in 𝓝 t, I.rootDefined (q₂ v) 2 ∧ q₂ v ≠ 0 := by
    filter_upwards [h, hA, hE] with v h hA hE
    exact ⟨h.2.2.2, hq₂ v ▸ mul_ne_zero (mul_ne_zero hν hE.2.2) (inv_ne_zero hA.2.2)⟩
  have kA := hA.self_of_nhds.1.hasDerivAt.continuousAt
  have kC := hC.self_of_nhds.1.hasDerivAt.continuousAt
  have kE := hE.self_of_nhds.1.hasDerivAt.continuousAt
  have sA := L.eventually_hasStrictDerivAt_root_comp hA
  have sC := L.eventually_hasStrictDerivAt_root_comp hC
  have sE := L.eventually_hasStrictDerivAt_root_comp hE
  have cq₁ : ContinuousAt q₁ t := by
    rw [funext hq₁]; exact (continuousAt_const.mul kC).mul (kA.inv₀ hA.self_of_nhds.2.2)
  have cq₂ : ContinuousAt q₂ t := by
    rw [funext hq₂]; exact (continuousAt_const.mul kE).mul (kA.inv₀ hA.self_of_nhds.2.2)
  have c1 := L.continuousAt_root_comp cq₁ q1.self_of_nhds
  have c2 := L.continuousAt_root_comp cq₂ q2.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  replace q2 := q2.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have hκ : ∀ᶠ v in 𝓝 t, κ v = κ t := by
    refine eventually_const_of_sq (K := ν * μ⁻¹)
      ((sC.self_of_nhds.2.2.hasDerivAt.continuousAt.mul c2).mul
        ((sE.self_of_nhds.2.2.hasDerivAt.continuousAt.mul c1).inv₀
          (mul_ne_zero sE.self_of_nhds.1 q1.self_of_nhds.2.2.2))) (mul_ne_zero hν (inv_ne_zero hμ)) ?_
    filter_upwards [hA, hC, hE, sC, sE, q1, q2] with v hA hC hE sC sE q1 q2
    have A0 := hA.2.2
    have C0 := hC.2.2
    have E0 := hE.2.2
    simp only [κ, mul_pow, inv_pow, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    rw [hq₁, hq₂]
    generalize a + b * v ^ 2 = A at A0 ⊢
    generalize c + d * v ^ 2 = C at C0 ⊢
    generalize e + f * v ^ 2 = E at E0 ⊢
    field_simp
  filter_upwards [hA, sA, hC, sC, sE, q1, q2, hκ] with v hA sA hC sC sE q1 q2 hκ
  have A0 := hA.2.2
  have y2 : y v ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by rw [mul_pow, inv_pow, sA.2.1]
  have h1 : 1 - b * y v ^ 2 = a * (a + b * v ^ 2)⁻¹ := by rw [y2]; field_simp; ring
  refine ⟨⟨hasStrictDerivAt_div_root_quadratic (r := fun v => I.root (a + b * v ^ 2) 2) sA,
    mul_ne_zero ha (inv_ne_zero (mul_ne_zero A0 sA.1))⟩, hκ, A0, y2, ⟨q1.2.2.2, q2.2.2.2⟩, ?_⟩
  rw [← hκ, h1, y2]
  have z1 : I.root (q₁ v) 2 ^ 2 * (a + b * v ^ 2) = μ * I.root (c + d * v ^ 2) 2 ^ 2 := by
    rw [q1.2.2.1, hq₁, sC.2.1, inv_mul_cancel_right₀ A0]
  have r1 := q1.2.2.2
  have r2 := q2.2.2.2
  obtain ⟨a0, -, -⟩ := sA
  obtain ⟨c0, -, -⟩ := sC
  obtain ⟨e0, -, -⟩ := sE
  simp only [κ, y']
  generalize I.root (q₁ v) 2 = R₁ at z1 r1 ⊢
  generalize I.root (q₂ v) 2 = R₂ at r2 ⊢
  generalize I.root (a + b * v ^ 2) 2 = RA at a0 ⊢
  generalize I.root (c + d * v ^ 2) 2 = RC at z1 c0 ⊢
  generalize I.root (e + f * v ^ 2) 2 = RE at e0 ⊢
  generalize a + b * v ^ 2 = A at A0 z1 ⊢
  field_simp
  linear_combination v ^ 2 * z1

end OSR.RubiExtension.Toolkit
