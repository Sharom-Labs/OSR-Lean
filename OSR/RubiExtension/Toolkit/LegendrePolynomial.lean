module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # The split cubic in Legendre coordinates -/
namespace OSR.RubiExtension.Toolkit

open Polynomial

/-- Internal branch polynomial in the Legendre coordinate. The cubic
Hermite reduction is performed in this coordinate, not before choosing it. -/
noncomputable def legendrePolynomial {K : Type*} [Field K] (k : K) : Polynomial K :=
  C 0 + C 1*X+C (-(1+k))*X^2+C k*X^3

theorem legendrePolynomial_squarefree {K : Type*} [Field K] {k : K} (hk₀ : k ≠ 0) (hk₁ : k ≠ 1) :
    Squarefree (legendrePolynomial k) := by
  let G (a : K) : Polynomial K := X-C a
  have hc {a b : K} (h : a ≠ b) : IsCoprime (G a) (G b) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hkI : k⁻¹ ≠ 1 := by simpa using hk₁
  have hg₂ : Squarefree (G 1*G k⁻¹) := squarefree_mul_iff.mpr
    ⟨(hc hkI.symm).isRelPrime,(irreducible_X_sub_C _).squarefree,(irreducible_X_sub_C _).squarefree⟩
  have hg₃ : Squarefree (G 0*(G 1*G k⁻¹)) := squarefree_mul_iff.mpr
    ⟨((hc zero_ne_one).mul_right (hc (inv_ne_zero hk₀).symm)).isRelPrime,
      (irreducible_X_sub_C _).squarefree,hg₂⟩
  have hu : IsUnit (C k) := hk₀.isUnit.map C
  have he : legendrePolynomial k = C k * (G 0*(G 1*G k⁻¹)) := by
    have hInv : C k * C k⁻¹ = (1 : Polynomial K) := by rw [← C_mul,mul_inv_cancel₀ hk₀,C_1]
    simp only [legendrePolynomial,G,map_zero,map_one,map_add,map_neg,zero_add,one_mul,sub_zero]
    linear_combination X*(X-1)*hInv
  rw [he]
  exact squarefree_mul_iff.mpr ⟨hu.isRelPrime_left,hu.squarefree,hg₃⟩

end OSR.RubiExtension.Toolkit
