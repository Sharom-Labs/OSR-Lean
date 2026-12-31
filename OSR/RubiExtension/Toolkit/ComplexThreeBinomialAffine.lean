module

public import OSR.RubiExtension.Toolkit.ComplexThreeBinomials
import OSR.RubiExtension.Toolkit.CollectedCubicIntegral
import OSR.RubiExtension.Toolkit.ComplexSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Original-variable complex three-binomial primitives with affine chart selection -/

namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial OSR.FractionalPower
open scoped BigOperators Classical

/-- For odd weight, the only possible nonbranch pole is at zero. If it
is retained, one compatible zero branch is enough; the algebraic cuts
are then avoided by choosing the nearest compatible branch. -/
theorem complex_three_binomial_odd_joint_affine_primitive {x : ℂ}
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hj : j < 0 → x ≠ 0)
    (hρ : Function.Injective (fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let ρ₄ (i : Fin 4) : ℂ := Fin.cases 0 ρ i
    let Y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
    let e (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
    let T := (Finset.univ.image ρ₄).filter fun v => (∑ i : Fin 4 with ρ₄ i = v, e i) < 0
    (j < 0 → (∀ i, ρ i ≠ 0) → ∃ i, x^2/ρ i ∈ Complex.slitPlane) →
    ∃ A B C : ℂ, (∀ t, (t-ρ 0)*(t-ρ 1)*(t-ρ 2) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ) (R : ℂ → ℂ), RationalGerm (cubicLegendreCoordinate A B (x^2)) D ∧
        HasDerivAt (fun t => (2 : ℂ)⁻¹*
          complexSplitCubicPrimitive T id R A B C (∏ i, b i) (x^2) Y D F E (t^2))
          (x^(2*j+1)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  classical
  intro ρ ρ₄ Y e T hgood
  let f (i : Fin 3) (t : ℂ) := a i+b i*t
  have hfac (i : Fin 3) (t : ℂ) : f i t = b i*(t-ρ i) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hf₀ (i : Fin 3) : f i (x^2) ≠ 0 := Complex.slitPlane_ne_zero (hsl i)
  have hr₀ (i : Fin 3) : x^2 ≠ ρ i := by
    intro he
    exact hf₀ i (by rw [hfac,he,sub_self,mul_zero])
  obtain ⟨hY₀,hY,hSq⟩ := complex_three_radical_affine_sheet a b hb hsl
  have hcut : ∃ A ∈ ({ρ 0,ρ 1,ρ 2} : Set ℂ), ∀ v ∈ T,
      v ≠ ρ 0 → v ≠ ρ 1 → v ≠ ρ 2 → (v-A)/(v-x^2) ∈ Complex.slitPlane := by
    by_cases hT : ∃ v ∈ T, v ≠ ρ 0 ∧ v ≠ ρ 1 ∧ v ≠ ρ 2
    · have hz (v : ℂ) (hv : v ∈ T) (h₀ : v ≠ ρ 0) (h₁ : v ≠ ρ 1) (h₂ : v ≠ ρ 2) : v = 0 := by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
        fin_cases i
        · rfl
        · exact (h₀ rfl).elim
        · exact (h₁ rfl).elim
        · exact (h₂ rfl).elim
      obtain ⟨v,hv,h₀,h₁,h₂⟩ := hT
      have hv₀ := hz v hv h₀ h₁ h₂
      subst v
      have hne (i : Fin 3) : ρ i ≠ 0 := by fin_cases i <;> first | exact h₀.symm | exact h₁.symm | exact h₂.symm
      have hS : (Finset.univ.filter fun i : Fin 4 => ρ₄ i = 0) = {0} := by
        ext i
        fin_cases i
        · simp [ρ₄]
        · simp [show ρ₄ 1 = ρ 0 from rfl, hne 0]
        · simp [show ρ₄ 2 = ρ 1 from rfl, hne 1]
        · simp [show ρ₄ 3 = ρ 2 from rfl, hne 2]
      have hj' := (Finset.mem_filter.mp hv).2
      change (∑ i ∈ Finset.univ.filter fun i : Fin 4 => ρ₄ i = 0, e i) < 0 at hj'
      rw [hS,Finset.sum_singleton] at hj'
      obtain ⟨i,hi⟩ := hgood hj' hne
      refine ⟨ρ i, by fin_cases i <;> simp, fun w hw ha hb hc => ?_⟩
      rw [hz w hw ha hb hc,zero_sub,zero_sub,neg_div_neg_eq]
      have he : ρ i / x^2 = (x^2/ρ i)⁻¹ := by rw [inv_div]
      rw [he]
      exact OSR.Toolkit.inv_mem_slitPlane hi
    · exact ⟨ρ 0,by simp,fun v hv h₀ h₁ h₂ => (hT ⟨v,hv,h₀,h₁,h₂⟩).elim⟩
  have hreg (i : Fin 4) : e i < 0 → x^2 ≠ ρ₄ i := by
    refine Fin.cases (motive := fun i => e i < 0 → x^2 ≠ ρ₄ i) ?_ (fun l _ => hr₀ l) i
    exact fun h => pow_ne_zero 2 (hj h)
  let g := ∏ i, b i^(p i+1)
  have hr : g*(∏ i, (x^2-ρ₄ i)^e i) = (x^2)^j*(∏ i, (f i (x^2))^(p i+1)) := by
    rw [Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ (0 : Fin 4) = 0 from rfl,
      show ∀ i : Fin 3, ρ₄ i.succ = ρ i from fun _ => rfl,sub_zero]
    simp_rw [hfac,mul_zpow,Finset.prod_mul_distrib]
    dsimp [g]
    ring
  obtain ⟨A,B,C,he,D,F,E,R,hD,hF⟩ := complex_collected_cubic_joint_affine_primitive Finset.univ ρ₄ (x := x^2) (Y := Y)
    (q := ∏ i, b i)
    (hρ.ne (show (0 : Fin 3) ≠ 1 by decide)) (hρ.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 3) ≠ 2 by decide)) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
    hY₀ hY hSq e g (fun i _ => hreg i) hcut
  rw [hr,mul_div_assoc] at hF
  refine ⟨A,B,C,he,D,F,E,R,hD,(square_pullback_odd j hF).congr_deriv ?_⟩
  have hh (i : Fin 3) := complex_binomial_half_order (hf₀ i) (p i)
  change x^(2*j+1)*((∏ i, f i (x^2)^(p i+1))/Y (x^2)) = _
  simp only [hh, Finset.prod_div_distrib, Y, f]

/-- With even weight and three nonzero distinct radical roots, a
compatible branch of the reciprocal cubic suffices even when the
rational coefficient has a pole at old infinity. The first reciprocal
substitution is fixed; only the subsequent affine ordering is chosen. -/
theorem complex_three_binomial_even_joint_affine_primitive {x : ℂ} (hx : x ≠ 0)
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ) (hb : ∀ i, b i ≠ 0)
    (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective (Fin.cases (0 : ℂ) fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let ρ₄ : Fin 4 → ℂ := Fin.cases 0 ρ
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*∏ i, ComplexFunctions.sqrt (a i+b i*t)
    let Z (v : ℂ) := v^2*Y v⁻¹
    let q := (∏ i, b i)*(-ρ 0)*(-ρ 1)*(-ρ 2)
    let τ : Option (Fin 4) → ℂ := fun i => i.elim 0 fun l => (ρ₄ l)⁻¹
    let T : Finset (Option (Fin 4)) := (Finset.univ.filter fun l => ρ₄ l ≠ 0).insertNone
    (∃ i, (x^2)⁻¹/(ρ i)⁻¹ ∈ Complex.slitPlane) →
    ∃ A B C : ℂ, ∃ (D : ℂ → ℂ) (F E : ℂ) (R : Option (Fin 4) → ℂ),
      HasDerivAt (fun t => -(2 : ℂ)⁻¹ *
        complexSplitCubicPrimitive T τ R A B C q (x^2)⁻¹ Z D F E (t^2)⁻¹)
        (x^(2*j)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  intro ρ ρ₄ Y Z q τ T hgood
  let y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
  let e : Fin 4 → ℤ := Fin.cases j (fun i => p i+1)
  let n (i : Fin 4) := (-(e i)).toNat
  let g := ∏ i, b i^(p i+1)
  let N : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 4, (X-C (ρ₄ i))^(e i).toNat
  have hfac (i : Fin 3) (t : ℂ) : a i+b i*t = b i*(t-ρ i) := by
    dsimp [ρ]
    field_simp [hb i]
    ring
  obtain ⟨hy,hyd,hys⟩ := complex_three_radical_affine_sheet (x := x) a b hb hsl
  have hx₂ : x^2 ≠ 0 := pow_ne_zero 2 hx
  have hY : Y (x^2) = x*y (x^2) := by
    change x*ComplexFunctions.sqrt (x^2/x^2)*y (x^2) = _
    rw [div_self hx₂, OSR.Toolkit.complex_sqrt_one,mul_one]
  have hYd : DifferentiableAt ℂ Y (x^2) := by
    have hd : HasStrictDerivAt (fun t : ℂ => t/x^2) (x^2)⁻¹ (x^2) := by
      simpa [div_eq_mul_inv,mul_comm] using (hasStrictDerivAt_id (x^2)).const_mul (x^2)⁻¹
    have hs : x^2/x^2 ∈ Complex.slitPlane := by simp [hx₂,Complex.mem_slitPlane_iff]
    exact ((OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hd hs).hasDerivAt.differentiableAt.const_mul x).mul hyd
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*((t-0)*(t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
    filter_upwards [hys] with t ht
    change (x*ComplexFunctions.sqrt (t/x^2)*y t)^2 = _
    have he : x^2*(t/x^2) = t := by field_simp [hx₂]
    rw [mul_pow,mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,he,show y t^2 = _ from ht]
    simp only [sub_zero]
    ring
  have hreg : ∀ i : Fin 4, x^2 ≠ ρ₄ i := by
    refine Fin.cases hx₂ fun i he => Complex.slitPlane_ne_zero (hsl i) ?_
    rw [hfac,show x^2 = ρ i from he,sub_self,mul_zero]
  have hB (i : Fin 4) : ρ₄ i = 0 ∨ ρ₄ i = ρ 0 ∨ ρ₄ i = ρ 1 ∨ ρ₄ i = ρ 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hr : N.eval (x^2)/(∏ i, (x^2-ρ₄ i)^n i) = (x^2)^j * ∏ i, (a i+b i*x^2)^(p i+1) := by
    rw [split_zpow_polynomial ρ₄ e g (x^2), Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ 0 = 0 from rfl,sub_zero,hfac,mul_zpow,Finset.prod_mul_distrib]
    simp only [g,ρ₄,Fin.cases_succ]
    ring
  have hcut : ∃ A ∈ ({(ρ 0)⁻¹,(ρ 1)⁻¹,(ρ 2)⁻¹} : Set ℂ), (x^2)⁻¹/A ∈ Complex.slitPlane := by
    obtain ⟨i,hi⟩ := hgood
    exact ⟨(ρ i)⁻¹,by fin_cases i <;> simp,hi⟩
  obtain ⟨A,B,C,_,D,F,E,R,_,h⟩ := complex_split_quartic_joint_affine_primitive
    (s := 0) (a := ρ 0) (b := ρ 1) (c := ρ 2)
    (hρ.ne (show (1 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 0 by decide))
    (hρ.ne (show (3 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 4) ≠ 3 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 3 by decide))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) (hY ▸ mul_ne_zero hx hy) hYd hSq
    (fun i _ k _ hik => hρ.ne hik) (fun i _ => hreg i) (fun i _ => hB i) n N (by simpa only [sub_zero] using hcut)
  rw [hr,hY] at h
  refine ⟨A,B,C,D,F,E,R,(square_pullback_even j hx hy h).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_⟩
  · simp only [q,Z,τ,T,ρ₄,ρ,sub_zero,zero_sub,zero_add,neg_mul,mul_neg]
  · simp only [← mul_div_assoc, Finset.prod_div_distrib, y, complex_binomial_half_order (Complex.slitPlane_ne_zero (hsl _))]

/-- With two half-orders and even weight, a nonbranch pole can come only
from the integer-order binomial. Any compatible zero branch is enough
for a joint affine ordering, including when the third binomial's zero
has been collected into a branch. -/
theorem complex_two_radical_even_joint_affine_primitive {x : ℂ} (hx : x ≠ 0)
    (a b c d e f : ℂ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : r < 0 → e+f*x^2 ≠ 0) (hinj : Function.Injective ![(0 : ℂ), -a/b, -c/d]) :
    let ρ : Fin 4 → ℂ := ![0, -a/b, -c/d, -e/f]
    let E : Fin 4 → ℤ := ![j,p+1,q+1,r]
    let M (v : ℂ) := ∑ i : Fin 4 with ρ i = v, E i
    let T := (Finset.univ.image ρ).filter fun v => M v < 0
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*
      (ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t))
    (ρ 3 ∈ T → ρ 3 ≠ 0 → ρ 3 ≠ ρ 1 → ρ 3 ≠ ρ 2 →
      ∃ A ∈ ({0,ρ 1,ρ 2} : Set ℂ), (ρ 3-A)/(ρ 3-x^2) ∈ Complex.slitPlane) →
    ∃ A B C : ℂ, (∀ t, t*(t-ρ 1)*(t-ρ 2) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E' : ℂ) (R : ℂ → ℂ), RationalGerm (cubicLegendreCoordinate A B (x^2)) D ∧
        HasDerivAt (fun t => (2 : ℂ)⁻¹*
          complexSplitCubicPrimitive T id R A B C (b*d) (x^2) Y D F E' (t^2))
          (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ)) *
            (c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*(e+f*x^2)^r) x := by
  classical
  intro ρ E M T Y hgood
  let U (t : ℂ) := a+b*t
  let V (t : ℂ) := c+d*t
  let W (t : ℂ) := e+f*t
  let y (t : ℂ) := ComplexFunctions.sqrt (U t)*ComplexFunctions.sqrt (V t)
  have hUf (t : ℂ) : U t = b*(t-ρ 1) := by
    change a+b*t = b*(t-(-a/b))
    field_simp [hb]
    ring
  have hVf (t : ℂ) : V t = d*(t-ρ 2) := by
    change c+d*t = d*(t-(-c/d))
    field_simp [hd]
    ring
  have hWf (t : ℂ) : W t = f*(t-ρ 3) := by
    change e+f*t = f*(t-(-e/f))
    field_simp [hf]
    ring
  have hx₂ : x^2 ≠ 0 := pow_ne_zero _ hx
  obtain ⟨hY,hy,hYd,hSq⟩ := complex_two_radical_even_sheet hx a b c d hb hd hU hV
  change Y (x^2) = x*y (x^2) at hY
  change (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (b*d)*((t-0)*(t-ρ 1)*(t-ρ 2)) at hSq
  have hreg (i : Fin 4) : E i < 0 → x^2 ≠ ρ i := by
    fin_cases i
    · exact fun _ => hx₂
    · intro _ he
      change x^2 = ρ 1 at he
      exact Complex.slitPlane_ne_zero hU (show U (x^2) = 0 by rw [hUf,he,sub_self,mul_zero])
    · intro _ he
      change x^2 = ρ 2 at he
      exact Complex.slitPlane_ne_zero hV (show V (x^2) = 0 by rw [hVf,he,sub_self,mul_zero])
    · intro ht he
      change x^2 = ρ 3 at he
      exact hW ht (show W (x^2) = 0 by rw [hWf,he,sub_self,mul_zero])
  have h₁ : (0 : ℂ) ≠ ρ 1 := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h₂ : (0 : ℂ) ≠ ρ 2 := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h₁₂ : ρ 1 ≠ ρ 2 := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hcut : ∃ A ∈ ({0,ρ 1,ρ 2} : Set ℂ), ∀ v ∈ T,
      v ≠ 0 → v ≠ ρ 1 → v ≠ ρ 2 → (v-A)/(v-x^2) ∈ Complex.slitPlane := by
    have hloc (v : ℂ) (hv : v ∈ T) (h0 : v ≠ 0) (h1 : v ≠ ρ 1) (h2 : v ≠ ρ 2) : v = ρ 3 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      fin_cases i
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · rfl
    by_cases h : ρ 3 ∈ T ∧ ρ 3 ≠ 0 ∧ ρ 3 ≠ ρ 1 ∧ ρ 3 ≠ ρ 2
    · obtain ⟨A,hA,hsl⟩ := hgood h.1 h.2.1 h.2.2.1 h.2.2.2
      refine ⟨A,hA,fun v hv h0 h1 h2 => ?_⟩
      rwa [hloc v hv h0 h1 h2]
    · refine ⟨0,by simp,fun v hv h0 h1 h2 => ?_⟩
      have he := hloc v hv h0 h1 h2
      subst v
      exact (h ⟨hv,h0,h1,h2⟩).elim
  let g := b^(p+1)*d^(q+1)*f^r
  have hr : g*(∏ i, (x^2-ρ i)^E i) =
      (x^2)^j*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change g*((x^2-0)^j*((x^2-ρ 1)^(p+1)*((x^2-ρ 2)^(q+1)*(x^2-ρ 3)^r))) = _
    rw [hUf,hVf,hWf]
    simp only [mul_zpow,sub_zero,g]
    ring
  obtain ⟨A,B,C,he,D,F,E',R,hD,hF⟩ := complex_collected_cubic_joint_affine_primitive
    (x := x^2) (Y := Y) Finset.univ ρ h₁ h₂ h₁₂ (mul_ne_zero hb hd)
    (hY ▸ mul_ne_zero hx hy) hYd hSq E g (fun i _ => hreg i) hcut
  rw [hr,hY] at hF
  refine ⟨A,B,C,fun t => by simpa only [sub_zero] using he t,D,F,E',R,hD,
    (square_pullback_even j hx hy hF).congr_deriv ?_⟩
  rw [complex_binomial_half_order (Complex.slitPlane_ne_zero hU) p,
    complex_binomial_half_order (Complex.slitPlane_ne_zero hV) q]
  change x^(2*j)*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r)/y (x^2) = _
  simp only [div_eq_mul_inv,mul_inv,y,U,V,W]
  ring

end OSR.RubiExtension.Toolkit
