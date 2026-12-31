module

public import OSR.RubiExtension.Toolkit.ThreeRadicalOrderedFourth
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Termination of the original-variable even moment reductions -/
namespace OSR.RubiExtension.Toolkit

/-- Derivation using precisely the orders in the two written monomial
recurrences and the three terminal moments. The index is half the
monomial exponent. No dispatch or choice of rule precedence is encoded. -/
inductive EvenMomentDerives : ℤ → Prop
  | zero : EvenMomentDerives 0
  | two : EvenMomentDerives 1
  | four : EvenMomentDerives 2
  | raise {j : ℤ} (h : j < 0) : EvenMomentDerives (j+1) →
      EvenMomentDerives (j+2) → EvenMomentDerives (j+3) → EvenMomentDerives j
  | lower {j : ℤ} (h : 3 ≤ j) : EvenMomentDerives (j-3) →
      EvenMomentDerives (j-2) → EvenMomentDerives (j-1) → EvenMomentDerives j

private def momentRank (j : ℤ) : ℕ := if j < 0 then (2-j).toNat else j.toNat

/-- Raising can cross zero, but only as far as the three terminal orders. -/
theorem evenMomentDerives (j : ℤ) : EvenMomentDerives j := by
  by_cases h : j < 0
  · exact .raise h (evenMomentDerives (j+1)) (evenMomentDerives (j+2)) (evenMomentDerives (j+3))
  by_cases hj : 3 ≤ j
  · exact .lower hj (evenMomentDerives (j-3)) (evenMomentDerives (j-2)) (evenMomentDerives (j-1))
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · exact .zero
  · exact .two
  · exact .four
termination_by momentRank j
decreasing_by all_goals (unfold momentRank; split <;> omega)

def momentRadicand (a b t : ℝ) : ℝ := a+b*t^2

/-- The product of the source roots, not the principal root of their product. -/
noncomputable def momentSheet (a b c d e f t : ℝ) : ℝ :=
  Real.sqrt (momentRadicand a b t)*Real.sqrt (momentRadicand c d t)*Real.sqrt (momentRadicand e f t)

/-- One boundary derivative gives both published polynomial remainders:
`h = m+1` for raising at zero and `h = m-5` for lowering at infinity. -/
private theorem moment_boundary {a b c d e f x : ℝ} (h : ℤ) (hx : x ≠ 0)
    (hU : 0 < momentRadicand a b x) (hV : 0 < momentRadicand c d x) (hW : 0 < momentRadicand e f x) :
    let Y := momentSheet a b c d e f
    let A := (h : ℝ)*(a*c*e)
    let B := ((h : ℝ)+1)*(b*c*e+a*d*e+a*c*f)
    let C := ((h : ℝ)+2)*(b*d*e+b*c*f+a*d*f)
    let D := ((h : ℝ)+3)*(b*d*f)
    HasDerivAt (fun t => t^h*Y t)
      (A*(x^(h-1)/Y x)+B*(x^(h+1)/Y x)+C*(x^(h+3)/Y x)+D*(x^(h+5)/Y x)) x := by
  intro Y A B C D
  have line (u v : ℝ) : HasDerivAt (momentRadicand u v) (2*v*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul v).const_add u using 1
    · rfl
    · simp [id_eq]; ring
  have dU := (Real.hasDerivAt_sqrt hU.ne').comp x (line a b)
  have dV := (Real.hasDerivAt_sqrt hV.ne').comp x (line c d)
  have dW := (Real.hasDerivAt_sqrt hW.ne').comp x (line e f)
  have sU := Real.sq_sqrt hU.le
  have sV := Real.sq_sqrt hV.le
  have sW := Real.sq_sqrt hW.le
  have nU := (Real.sqrt_pos.mpr hU).ne'
  have nV := (Real.sqrt_pos.mpr hV).ne'
  have nW := (Real.sqrt_pos.mpr hW).ne'
  refine ((hasDerivAt_zpow h x (Or.inl hx)).fun_mul ((dU.fun_mul dV).fun_mul dW)).congr_deriv ?_
  rw [show x^h = x^(h-1)*x by rw [← zpow_add_one₀ hx]; congr 1; omega,
    show x^(h+1) = x^(h-1)*x^2 by rw [← zpow_ofNat, ← zpow_add₀ hx]; congr 1; omega,
    show x^(h+3) = x^(h-1)*x^4 by rw [← zpow_ofNat, ← zpow_add₀ hx]; congr 1; omega,
    show x^(h+5) = x^(h-1)*x^6 by rw [← zpow_ofNat, ← zpow_add₀ hx]; congr 1; omega]
  dsimp only [Y, momentSheet, Function.comp_apply]
  generalize Real.sqrt (momentRadicand a b x) = u at sU nU ⊢
  generalize Real.sqrt (momentRadicand c d x) = v at sV nV ⊢
  generalize Real.sqrt (momentRadicand e f x) = w at sW nW ⊢
  field_simp [nU,nV,nW,zpow_ne_zero _ hx]
  dsimp [A,B,C,D,momentRadicand] at sU sV sW ⊢
  -- Reduce the numerator using the three square-root identities.
  simp only [← mul_assoc] at *
  linear_combination (h : ℝ) * (v^2*w^2*sU+(a+b*x^2)*w^2*sV+
    (a+b*x^2)*(c+d*x^2)*sW) + x^2*
    (b*(w^2*sV+(c+d*x^2)*sW)+d*(w^2*sU+(a+b*x^2)*sW)+
     f*(v^2*sU+(a+b*x^2)*sV))

/-- The written monomial steps close the entire even-order family whenever
all three terminal moments are available in the same chart. In particular,
no order-sum resonance occurs in the lowering range. -/
theorem even_moments_of_three_terminals {a b c d e f x : ℝ}
    (hx : x ≠ 0) (hU : 0 < momentRadicand a b x) (hV : 0 < momentRadicand c d x)
    (hW : 0 < momentRadicand e f x) (hAce : a*c*e ≠ 0) (hBdf : b*d*f ≠ 0)
    (S : Submodule ℝ (ℝ → ℝ))
    (hAlg : ∀ h : ℤ, (fun t => t^h*momentSheet a b c d e f t) ∈ S)
    (hSeed : ∀ i : Fin 3, ∃ H ∈ S, HasDerivAt H (x^(2*(i : ℤ))/momentSheet a b c d e f x) x)
    (j : ℤ) : ∃ H ∈ S, HasDerivAt H (x^(2*j)/momentSheet a b c d e f x) x := by
  let Y := momentSheet a b c d e f
  let P (v : ℝ) := ∃ H ∈ S, HasDerivAt H v x
  have addP {u v : ℝ} : P u → P v → P (u+v) := by
    rintro ⟨F,hF,dF⟩ ⟨G,hG,dG⟩
    exact ⟨F+G,S.add_mem hF hG,dF.fun_add dG⟩
  have subP {u v : ℝ} : P u → P v → P (u-v) := by
    rintro ⟨F,hF,dF⟩ ⟨G,hG,dG⟩
    exact ⟨F-G,S.sub_mem hF hG,dF.fun_sub dG⟩
  have smulP (c : ℝ) {u : ℝ} : P u → P (c*u) := by
    rintro ⟨F,hF,dF⟩
    exact ⟨c • F,S.smul_mem c hF,dF.const_mul c⟩
  have step (h : ℤ) : P ((h : ℝ)*(a*c*e)*(x^(h-1)/Y x)+
      ((h : ℝ)+1)*(b*c*e+a*d*e+a*c*f)*(x^(h+1)/Y x)+
      ((h : ℝ)+2)*(b*d*e+b*c*f+a*d*f)*(x^(h+3)/Y x)+
      ((h : ℝ)+3)*(b*d*f)*(x^(h+5)/Y x)) :=
    ⟨_,hAlg h,moment_boundary h hx hU hV hW⟩
  change P (x^(2*j)/Y x)
  induction evenMomentDerives j with
  | zero => exact hSeed 0
  | two => exact hSeed 1
  | four => exact hSeed 2
  | @raise j hj _ _ _ p₁ p₂ p₃ =>
    let h := 2*j+1
    have eq₀ : h-1 = 2*j := by dsimp [h]; omega
    have eq₁ : h+1 = 2*(j+1) := by dsimp [h]; omega
    have eq₂ : h+3 = 2*(j+2) := by dsimp [h]; omega
    have eq₃ : h+5 = 2*(j+3) := by dsimp [h]; omega
    have h0 : h ≠ 0 := by dsimp [h]; omega
    let A := (h : ℝ)*(a*c*e)
    have nA : A ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h0) hAce
    have st := step h
    rw [eq₀,eq₁,eq₂,eq₃] at st
    have hdiff := subP (subP (subP st (smulP (((h : ℝ)+3)*(b*d*f)) p₃))
      (smulP (((h : ℝ)+2)*(b*d*e+b*c*f+a*d*f)) p₂))
      (smulP (((h : ℝ)+1)*(b*c*e+a*d*e+a*c*f)) p₁)
    have hmain : P (A*(x^(2*j)/Y x)) := by
      simpa only [add_sub_cancel_right] using hdiff
    simpa only [← mul_assoc, inv_mul_cancel₀ nA, one_mul] using smulP A⁻¹ hmain
  | @lower j hj _ _ _ p₁ p₂ p₃ =>
    let h := 2*j-5
    have eq₀ : h-1 = 2*(j-3) := by dsimp [h]; omega
    have eq₁ : h+1 = 2*(j-2) := by dsimp [h]; omega
    have eq₂ : h+3 = 2*(j-1) := by dsimp [h]; omega
    have eq₃ : h+5 = 2*j := by dsimp [h]; omega
    let D := ((h : ℝ)+3)*(b*d*f)
    have nD : D ≠ 0 := mul_ne_zero (by
      have hi : 0 < h+3 := by dsimp [h]; omega
      exact (show 0 < (h : ℝ)+3 by exact_mod_cast hi).ne') hBdf
    have st := step h
    rw [eq₀,eq₁,eq₂,eq₃] at st
    have hdiff := subP st (addP (addP (smulP ((h : ℝ)*(a*c*e)) p₁)
      (smulP (((h : ℝ)+1)*(b*c*e+a*d*e+a*c*f)) p₂))
      (smulP (((h : ℝ)+2)*(b*d*e+b*c*f+a*d*f)) p₃))
    have hmain : P (D*(x^(2*j)/Y x)) := by
      simpa only [add_sub_cancel_left] using hdiff
    simpa only [← mul_assoc, inv_mul_cancel₀ nD, one_mul] using smulP D⁻¹ hmain

/-- All even weights on an ordered real exterior component with nonzero
intercepts and slopes. The span consists of the algebraic boundaries and
exactly the three moments supplied by the written exterior terminals. -/
theorem ordered_even_three_radical_moments {a b c d e f x : ℝ}
    (he : e < 0) (hT : 0 < b*c-a*d) (hD : 0 < a*f-b*e)
    (hAce : a*c*e ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let Y := momentSheet a b c d e f
    ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ j : ℤ, ∃ H ∈ Submodule.span ℝ ({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)),
        HasDerivAt H (x^(2*j)/Y x) x := by
  intro Y
  obtain ⟨_,_,hf,hx,_,_,_,dF,_,dP⟩ := real_three_radical_ordered_chart he hD hT hU hV hW
  obtain ⟨_,_,_,_,_,_,_,dQ⟩ := real_three_radical_ordered_fourth he hb hd hD hT hU hV hW
  have hF : HasDerivAt _ (Y x)⁻¹ x := dF
  have hP : HasDerivAt _ (x^2/Y x) x := dP hb
  have hQ : HasDerivAt _ (x^4/Y x) x := dQ
  refine ⟨_,_,_,hF,hP,hQ,?_⟩
  apply even_moments_of_three_terminals hx hU hV hW hAce (mul_ne_zero (mul_ne_zero hb hd) hf.ne')
  · exact fun h => Submodule.subset_span (Or.inr ⟨h,rfl⟩)
  · intro i
    let primitiveOf {H : ℝ → ℝ} {v : ℝ} (_ : HasDerivAt H v x) := H
    fin_cases i
    · exact ⟨primitiveOf hF,Submodule.subset_span (Or.inl (Set.mem_insert _ _)),by simpa [primitiveOf,Y] using hF⟩
    · exact ⟨primitiveOf hP,Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),by simpa [primitiveOf,Y] using hP⟩
    · exact ⟨primitiveOf hQ,Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),by simpa [primitiveOf,Y] using hQ⟩

open scoped BigOperators in
/-- Distinct negative intercepts on the regular real source domain admit an
ordered binding for all even weights, with no change to the product of the
three source roots. This is coverage by mathematical rule applications,
not a claim about the released dispatcher's choice of downvalue. -/
theorem negative_intercept_even_three_radical_moments (a b : Fin 3 → ℝ) {x : ℝ}
    (ha : ∀ i, a i < 0) (hp : ∀ i, 0 < a i+b i*x^2)
    (hρ : Function.Injective (fun i => -a i/b i)) :
    let Y (t : ℝ) := ∏ i : Fin 3, Real.sqrt (a i+b i*t^2)
    ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ j : ℤ, ∃ H ∈ Submodule.span ℝ ({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)),
        HasDerivAt H (x^(2*j)/Y x) x := by
  intro Y
  obtain ⟨i,j,k,hji,hik,he,hb,hD,hT⟩ := negative_intercepts_ordered_pole_binding a b ha hp hρ
  have bd : 0 < b j := pos_of_mul_pos_left
    (show 0 < b j*x^2 by linarith only [ha j,hp j]) (sq_nonneg x)
  have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ hji)
  have hjk : j ≠ k := by rintro rfl; exact (lt_irrefl _ (hji.trans hik))
  have hik' : i ≠ k := by rintro rfl; exact (lt_irrefl _ hik)
  have hY : momentSheet (a i) (b i) (a j) (b j) (a k) (b k) = Y := by
    funext t
    simp only [momentSheet,momentRadicand,Y,Fin.prod_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | ac_rfl
  have H := ordered_even_three_radical_moments he hT hD
    (mul_ne_zero (mul_ne_zero (ha i).ne (ha j).ne) (ha k).ne) hb bd.ne'
    (hp i) (hp j) (hp k)
  dsimp only at H
  rw [hY] at H
  exact H

end OSR.RubiExtension.Toolkit
