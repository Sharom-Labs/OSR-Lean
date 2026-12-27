module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.EllipticScaledArcsine

@[expose] public section
noncomputable section

/-! The scaled arcsine coordinate for exterior quartics, and its weighted primitive. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- The weighted exterior primitive uses the quotient-root prefactor without splitting
    principal roots. This also works for a nonreal quadratic coefficient. -/
theorem hasDerivAt_weighted_exterior_scaled_arcsine {α β k t : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hβ' : β - 1 ≠ 0) (hk : k ≠ 0)
    (hP : α + β * t ^ 2 ∈ Complex.slitPlane)
    (hU : (α + β * t ^ 2 - t ^ 2) / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hV : α / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hA : k * (α + β * t ^ 2) * (α + β * t ^ 2 - t ^ 2) ∈ Complex.slitPlane) :
    let P := fun x : ℂ => α + β * x ^ 2
    let Q := fun x : ℂ => P x - x ^ 2
    let A := fun x : ℂ => k * P x * Q x
    let K := fun x : ℂ => ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (Q x / P x) /
      (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (α / P x))
    let φ := fun x : ℂ => ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))
    HasDerivAt (fun x => x * Q x / ((β - 1) * ComplexFunctions.sqrt (A x)) -
      (α / (β * (β - 1))) * (K x * complexEllipticE (φ x) β))
      ((t ^ 2 + α / β) / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let P := fun x : ℂ => α + β * x ^ 2
  let Q := fun x : ℂ => P x - x ^ 2
  let A := fun x : ℂ => k * P x * Q x
  change A t ∈ Complex.slitPlane at hA
  obtain ⟨_, dE⟩ := hasDerivAt_elliptic_scaled_arcsine_ratio hα hk hP hU hV hA
  let u := ComplexFunctions.sqrt (A t)
  have u0 : u ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hA
  have p0 : P t ≠ 0 := Complex.slitPlane_ne_zero hP
  have id' := hasDerivAt_id' t
  have dP : HasDerivAt P (2 * β * t) t :=
    (((id'.fun_pow 2).const_mul β).const_add α).congr_deriv (by simp; ring)
  have dQ : HasDerivAt Q (2 * (β - 1) * t) t :=
    (dP.sub (id'.fun_pow 2)).congr_deriv (by simp; ring)
  have dA := ((dP.const_mul k).fun_mul dQ)
  refine (((id'.fun_mul dQ).div ((dA.cpow_const (c := (2 : ℂ)⁻¹) hA).const_mul (β - 1))
    (mul_ne_zero hβ' u0)).sub (dE.const_mul (α / (β * (β - 1))))).congr_deriv ?_
  rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  change ((1 * Q t + t * (2 * (β - 1) * t)) * ((β - 1) * u) -
      t * Q t * ((β - 1) * ((2 : ℂ)⁻¹ * u⁻¹ *
      (k * (2 * β * t) * Q t + k * P t * (2 * (β - 1) * t))))) /
      ((β - 1) * u) ^ 2 - α / (β * (β - 1)) * ((α / P t) / u) =
      (t ^ 2 + α / β) / u
  have us : u ^ 2 = k * P t * Q t := SymbolicDerivative.FnC.sqrt_sq _
  generalize u = z at u0 us ⊢
  field_simp [u0, p0, hβ, hβ']
  simp only [pow_succ z 2, us]
  dsimp only [Q, P]
  ring

/-- The normalized exterior factors. No reality hypothesis on the middle coefficient is needed. -/
theorem exterior_scaled_arcsine_coefficients {a b c D : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hD : D ≠ 0) (hdisc : D ^ 2 = b ^ 2 - 4 * a * c) :
    let α := a / D
    let β := (b + D) / (2 * D)
    let k := D ^ 2 / a
    α ≠ 0 ∧ β ≠ 0 ∧ β - 1 ≠ 0 ∧ k ≠ 0 ∧
      ∀ x : ℂ, a + b * x ^ 2 + c * x ^ 4 = k * (α + β * x ^ 2) * (α + β * x ^ 2 - x ^ 2) := by
  dsimp only
  have hp : b + D ≠ 0 := by
    intro h
    have hb : b = -D := by linear_combination h
    have he : 4 * a * c = 0 := by rw [hb, neg_sq] at hdisc; linear_combination hdisc
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hc he
  have hm : b - D ≠ 0 := by
    intro h
    have hb : b = D := sub_eq_zero.mp h
    have he : 4 * a * c = 0 := by rw [hb] at hdisc; linear_combination hdisc
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hc he
  refine ⟨div_ne_zero ha hD, div_ne_zero hp (mul_ne_zero (by norm_num) hD), ?_,
    div_ne_zero (pow_ne_zero 2 hD) ha, fun x => ?_⟩
  · have he : (b + D) / (2 * D) - 1 = (b - D) / (2 * D) := by field_simp; ring
    rw [he]
    exact div_ne_zero hm (mul_ne_zero (by norm_num) hD)
  · field_simp
    linear_combination x ^ 4 * hdisc

/-- The denominator of each normalized cut is nonzero wherever the quartic is nonzero. -/
theorem exterior_scaled_arcsine_hasNonzeroDerivativeNear {α β t : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hP : ∀ᶠ x in 𝓝 t, α + β * x ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t (fun x => α + β * x ^ 2) ∧
    HasNonzeroDerivativeNear t (fun x => (α + β * x ^ 2 - x ^ 2) * (α + β * x ^ 2)⁻¹) ∧
    HasNonzeroDerivativeNear t (fun x => α * (α + β * x ^ 2)⁻¹) := by
  refine ⟨((HasNonzeroDerivativeNear.sq t).const_mul hβ).const_add α, ?_, ?_⟩
  · have hn : (β - 1) * α + -(α * β) ≠ 0 := by
      convert neg_ne_zero.mpr hα using 1; ring
    refine (HasNonzeroDerivativeNear.quadratic_ratio hα hα hn hP).congr (fun x => ?_)
    rw [mul_inv]
    field_simp [hα]
    ring
  · have hn : (0 : ℂ) * α + -(α * β) ≠ 0 := by simpa using neg_ne_zero.mpr (mul_ne_zero hα hβ)
    refine (HasNonzeroDerivativeNear.quadratic_ratio hα hα hn hP).congr (fun x => ?_)
    rw [mul_inv]
    field_simp [hα]
    simp

def exteriorDisc : Expr :=
  .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))

def exteriorD : Expr := .app2 .root exteriorDisc (.int 2)

def exteriorScale : Expr := .pow (.app2 .mul (.int 2) exteriorD) (.int (-1))

def exteriorAlpha : Expr := .app2 .mul (.var "a") (.pow exteriorD (.int (-1)))

def exteriorP : Expr := .app2 .mul
  (.app2 .add (.app2 .mul (.int 2) (.var "a"))
    (.app2 .mul (.app2 .add (.var "b") exteriorD) (.pow (.var "x") (.int 2)))) exteriorScale

def exteriorV : Expr := .app2 .mul exteriorAlpha (.pow exteriorP (.int (-1)))

def exteriorU : Expr := .app2 .mul (.app2 .sub exteriorP (.pow (.var "x") (.int 2)))
  (.pow exteriorP (.int (-1)))

theorem exterior_discriminant {a b c : ℂ} {E : HeadInterpretation ℂ}
    (h : (FieldInterpretation.complex.withHeadInterpretation E).lt (0 : ℂ) (b ^ 2 + -(4 * a * c))) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let D := I.root (b ^ 2 + -(4 * a * c)) 2
    I.rootDefined (b ^ 2 + -(4 * a * c)) 2 ∧ D ≠ 0 ∧ D ^ 2 = b ^ 2 - 4 * a * c := by
  let z := b ^ 2 + -(4 * a * c)
  have hz : z ∈ Complex.slitPlane := Or.inl h.2.2
  exact ⟨⟨intValue?_two_complex, Or.inl hz⟩, sqrt_ne_zero_of_mem_slitPlane hz,
    (SymbolicDerivative.FnC.sqrt_sq z).trans (sub_eq_add_neg _ _).symm⟩

/-- The three cuts are defined wherever the quartic is nonzero, and are each thin. -/
theorem exterior_trinomial_cuts (E : HeadInterpretation ℂ) {env : String → ℂ} {t : ℂ}
    (ha0 : env "a" ≠ 0) (hc0 : env "c" ≠ 0)
    (hd : (FieldInterpretation.complex.withHeadInterpretation E).lt 0
      (env "b" ^ 2 + -(4 * env "a" * env "c")))
    (hA : ∀ᶠ x in 𝓝 t, env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ∈ Complex.slitPlane)
    (cut : Expr) (hcut : cut ∈ [exteriorP, exteriorU, exteriorV]) :
    (∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) cut) ∧
    HasNonzeroDerivativeNear t (fun x => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) cut) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  generalize haeq : env "a" = a, hbeq : env "b" = b, hceq : env "c" = c at *
  obtain ⟨hDdef, hD0, hDsq⟩ := exterior_discriminant hd
  generalize hD : (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = D at *
  let α := a / D
  let β := (b + D) / (2 * D)
  let P := fun x : ℂ => α + β * x ^ 2
  obtain ⟨hα, hβ, _, _, fac⟩ := exterior_scaled_arcsine_coefficients ha0 hc0 hD0 hDsq
  have hp : ∀ᶠ x in 𝓝 t, P x ≠ 0 := hA.mono fun x hx hz =>
    Complex.slitPlane_ne_zero hx (by rw [fac x, show α + β * x ^ 2 = 0 from hz, mul_zero, zero_mul])
  have hTwoD : (2 : ℂ) * D ≠ 0 := mul_ne_zero (by norm_num) hD0
  have pval (x : ℂ) : (2 * a + (b + D) * x ^ 2) * (2 * D)⁻¹ = P x := by
    dsimp only [P, α, β]
    field_simp
  have hraw (x : ℂ) : (2 * a + (b + D) * x ^ 2) * (D⁻¹ * 2⁻¹) = P x := by
    rw [mul_comm D⁻¹, ← mul_inv]; exact pval x
  have hinv (x : ℂ) : (2 * D * (2 * a + (b + D) * x ^ 2)⁻¹) = (P x)⁻¹ := by
    rw [← pval]
    simp only [mul_inv, inv_inv]; ac_rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcut
  obtain rfl | rfl | rfl := hcut
  all_goals
    have ds := exterior_scaled_arcsine_hasNonzeroDerivativeNear hα hβ hp
    refine ⟨hp.mono fun x hx => ?_, ?_⟩
    · have hz : 2 * a + (b + D) * x ^ 2 ≠ 0 := fun h => hx (by rw [← pval, h, zero_mul])
      simp [exteriorP, exteriorU, exteriorV, exteriorAlpha, exteriorScale, exteriorD, exteriorDisc,
        DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, neg_mul, hD, hDdef, hD0, hTwoD,
        hraw, hz, hx, haeq, hbeq, hceq]
    · first
      | exact ds.1.congr fun x => by
          simp [exteriorP, exteriorScale, exteriorD, exteriorDisc, evalWithPowers, K.pow_neg_one,
            K.pow_two, neg_mul, hD, hraw, haeq, hbeq, hceq, P, α, β]
      | exact ds.2.1.congr fun x => by
          simp [exteriorU, exteriorP, exteriorScale, exteriorD, exteriorDisc, evalWithPowers, K.pow_neg_one,
            K.pow_two, neg_mul, hD, hraw, hinv, haeq, hbeq, hceq, P, α, β]
      | exact ds.2.2.congr fun x => by
          simp [exteriorV, exteriorAlpha, exteriorP, exteriorScale, exteriorD, exteriorDisc, evalWithPowers,
            K.pow_neg_one, K.pow_two, neg_mul, hD, hinv, haeq, hbeq, hceq, P, α, β, div_eq_mul_inv]

end OSR.Toolkit
