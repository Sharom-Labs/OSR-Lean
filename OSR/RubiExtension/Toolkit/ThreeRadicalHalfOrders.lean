module

public import OSR.RubiExtension.Toolkit.ThreeRadicalEvenMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.RubiExtension.Chapter01.Section01_01_02.RaiseQuadraticPole
import OSR.RubiExtension.Toolkit.ThreeRadicalPositiveMoments

@[expose] public section

/-! # Original-variable half-order reduction at distinct quadratic roots -/
namespace OSR.RubiExtension.Toolkit

/-- The integer index `p` denotes the binomial exponent `p−1/2`. -/
noncomputable def halfOrder (p : ℤ) : ℝ := (p : ℝ)-1/2

/-- The original even-weight kernel, with three odd half-integer orders. -/
noncomputable def halfOrderKernel (U V W : ℝ) (x : ℝ) (m p q r : ℤ) : ℝ :=
  x^(2*m)*U^(halfOrder p)*V^(halfOrder q)*W^(halfOrder r)

private theorem halfOrder_shift (p : ℤ) : halfOrder (p+1) = halfOrder p+1 := by
  simp [halfOrder]; ring

private theorem halfOrder_step (m p q r : ℤ) {a b c d e f x : ℝ} (hx : x ≠ 0 ∨ 0 ≤ m)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let U := momentRadicand a b
    let V := momentRadicand c d
    let W := momentRadicand e f
    let j := (2*m+1 : ℤ)
    let A := halfOrder (p+1)
    let B := halfOrder (q+1)
    let C := halfOrder (r+1)
    HasDerivAt (fun t => t^j*(U t)^A*(V t)^B*(W t)^C)
      (halfOrderKernel (U x) (V x) (W x) x m p q r *
        ((j : ℝ)*U x*V x*W x + 2*x^2*(b*A*V x*W x+d*B*U x*W x+f*C*U x*V x))) x := by
  intro U V W j A B C
  have line (a b : ℝ) : HasDerivAt (momentRadicand a b) (2*b*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul b).const_add a using 1
    · rfl
    · simp [id_eq]; ring
  have dU := (Real.hasDerivAt_rpow_const (p := A) (Or.inl hU.ne')).comp x (line a b)
  have dV := (Real.hasDerivAt_rpow_const (p := B) (Or.inl hV.ne')).comp x (line c d)
  have dW := (Real.hasDerivAt_rpow_const (p := C) (Or.inl hW.ne')).comp x (line e f)
  refine ((((hasDerivAt_zpow j x (hx.imp_right (by dsimp [j]; omega))).fun_mul dU).fun_mul dV).fun_mul dW).congr_deriv ?_
  dsimp only [Function.comp_apply,halfOrderKernel]
  have ej : j-1 = 2*m := by dsimp [j]; omega
  have ex : x^j = x^(2*m)*x := by
    change x^(2*m+1) = _
    rw [zpow_add' (hx.imp_right (fun hm => Or.inl (by omega))), zpow_one]
  rw [ej,ex]
  dsimp only [A,B,C]
  rw [halfOrder_shift,halfOrder_shift,halfOrder_shift,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
  simp only [U,V,W,momentRadicand]

  rw [Real.rpow_add_one hU.ne', Real.rpow_add_one hV.ne',Real.rpow_add_one hW.ne']
  ring

/-- Expand just the polynomial multiplier of the published pole-raising
rule in `x²`. Its three children differ only in their even monomial power. -/
theorem half_order_raise_boundary (m p q r : ℤ) {a b c d e f x : ℝ} (hx : x ≠ 0 ∨ 0 ≤ m)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let U := momentRadicand a b
    let V := momentRadicand c d
    let W := momentRadicand e f
    let A := halfOrder (p+1)
    let B := halfOrder (q+1)
    let C := halfOrder (r+1)
    let j := (2*m+1 : ℤ)
    let δ := b*c-a*d
    let γ := b*e-a*f
    let K := -2*a*A*δ*γ
    let l := (j : ℝ)+2*A
    let R₀ := l*b^2*c*e-2*a*A*(d*γ+f*δ+d*f*a)
    let R₁ := l*b^2*(c*f+d*e)-2*a*A*d*f*b+2*b^2*(d*B*e+f*C*c)
    let R₂ := b^2*d*f*(l+2*(B+C))
    let F := halfOrderKernel (U x) (V x) (W x) x
    HasDerivAt (fun t => b^2*(t^j*(U t)^A*(V t)^B*(W t)^C))
      (K*F m p q r + R₀*F m (p+1) q r + R₁*F (m+1) (p+1) q r + R₂*F (m+2) (p+1) q r) x := by
  intro U V W A B C j δ γ K l R₀ R₁ R₂ F
  refine ((halfOrder_step m p q r hx hU hV hW).const_mul (b^2)).congr_deriv ?_
  let D := (j : ℝ)*U x*V x*W x+2*x^2*(b*A*V x*W x+d*B*U x*W x+f*C*U x*V x)
  change b^2*(F m p q r*D) = _
  have hder : b^2*D = K+U x*(R₀+R₁*x^2+R₂*x^4) := by
    let R := l*((δ+d*U x)*(γ+f*U x))-2*a*A*(d*γ+f*δ+d*f*U x)+
      2*(U x-a)*(d*B*(γ+f*U x)+f*C*(δ+d*U x))
    have h := OSR.RubiExtension.RaiseQuadraticPole.quadratic_pole_weight_identity
      a b c d e f (j-1 : ℝ) (A-1) (B-1) (C-1) (x^2)
    simp only [sub_add_cancel] at h
    calc
      _ = K+U x*R := h
      _ = _ := by
        dsimp [R,R₀,R₁,R₂,l,δ,γ,U,momentRadicand]
        ring
  have h1 : F m (p+1) q r = U x*F m p q r := by
    dsimp only [F,halfOrderKernel,U,V,W,momentRadicand]
    rw [halfOrder_shift, Real.rpow_add_one hU.ne']
    ring
  have h2 (i : ℤ) (n : ℕ) (hi : 2*(i-m) = n) : F i (p+1) q r = x^n*F m (p+1) q r := by
    have hz : x^(2*i) = x^(2*m)*x^n := by
      by_cases hn : n = 0
      · have h : i = m := by omega
        simp [hn,h]
      rw [← zpow_natCast, ← zpow_add' (m := 2*m) (hx.imp_right (fun hm => Or.inl (by omega)))]
      congr 1
      omega
    dsimp only [F,halfOrderKernel,U,V,W,momentRadicand]
    rw [hz]
    ring
  rw [← mul_assoc, mul_comm (b^2) (F m p q r), mul_assoc,hder,
    h2 (m+1) 2 (by omega),h2 (m+2) 4 (by omega),h1]
  ring

private theorem half_order_induction (P : ℤ → ℤ → Prop)
    (base : ∀ m, P m 0)
    (raise : ∀ m p, p < 0 → P m (p+1) → P (m+1) (p+1) → P (m+2) (p+1) → P m p)
    (lower : ∀ m p, 0 < p → P m (p-1) → P (m+1) (p-1) → P m p)
    (m p : ℤ) : P m p := by
  rcases lt_trichotomy p 0 with h | rfl | h
  · exact raise m p h (half_order_induction P base raise lower m (p+1))
      (half_order_induction P base raise lower (m+1) (p+1))
      (half_order_induction P base raise lower (m+2) (p+1))
  · exact base m
  · exact lower m p h (half_order_induction P base raise lower m (p-1))
      (half_order_induction P base raise lower (m+1) (p-1))
termination_by p.natAbs
decreasing_by all_goals omega

/-- A space of available primitives, evaluated at the regular source point. -/
def HasMomentPrimitive (S : Submodule ℝ (ℝ → ℝ)) (x v : ℝ) : Prop :=
  ∃ H ∈ S, HasDerivAt H v x

private theorem HasMomentPrimitive.add {S : Submodule ℝ (ℝ → ℝ)} {x u v : ℝ}
    (hu : HasMomentPrimitive S x u) (hv : HasMomentPrimitive S x v) : HasMomentPrimitive S x (u+v) := by
  obtain ⟨F,hF,dF⟩ := hu
  obtain ⟨G,hG,dG⟩ := hv
  exact ⟨F+G,S.add_mem hF hG,dF.fun_add dG⟩

private theorem HasMomentPrimitive.sub {S : Submodule ℝ (ℝ → ℝ)} {x u v : ℝ}
    (hu : HasMomentPrimitive S x u) (hv : HasMomentPrimitive S x v) : HasMomentPrimitive S x (u-v) := by
  obtain ⟨F,hF,dF⟩ := hu
  obtain ⟨G,hG,dG⟩ := hv
  exact ⟨F-G,S.sub_mem hF hG,dF.fun_sub dG⟩

private theorem HasMomentPrimitive.scale {S : Submodule ℝ (ℝ → ℝ)} {x v : ℝ} (k : ℝ)
    (hv : HasMomentPrimitive S x v) : HasMomentPrimitive S x (k*v) := by
  obtain ⟨G,hG,dG⟩ := hv
  exact ⟨k • G,S.smul_mem k hG,dG.const_mul k⟩

/-- The written pole-raising and positive-order transfer steps reduce one
half-order index to zero. The monomial order may change but remains even.
The other two binomial exponents do not change in any residual. -/
theorem reduce_one_half_order {S : Submodule ℝ (ℝ → ℝ)} {a b c d e f x : ℝ}
    (ha : a ≠ 0) (hδ : b*c-a*d ≠ 0) (hγ : b*e-a*f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2)
    (q r : ℤ)
    (hAlg : ∀ (j p : ℤ), (fun t => t^j*(momentRadicand a b t)^(halfOrder p)*
      (momentRadicand c d t)^(halfOrder (q+1))*(momentRadicand e f t)^(halfOrder (r+1))) ∈ S)
    (hBase : ∀ m, (x ≠ 0 ∨ 0 ≤ m) → HasMomentPrimitive S x (halfOrderKernel (a+b*x^2) (c+d*x^2) (e+f*x^2) x m 0 q r))
    (m p : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) : HasMomentPrimitive S x (halfOrderKernel (a+b*x^2) (c+d*x^2) (e+f*x^2) x m p q r) := by
  let F (m p : ℤ) := halfOrderKernel (a+b*x^2) (c+d*x^2) (e+f*x^2) x m p q r
  change HasMomentPrimitive S x (F m p)
  refine half_order_induction (fun m p => (x ≠ 0 ∨ 0 ≤ m) → HasMomentPrimitive S x (F m p))
    hBase ?_ ?_ m p hx
  · intro m p hp h₀ h₁ h₂ hx
    let A := halfOrder (p+1)
    let B := halfOrder (q+1)
    let C := halfOrder (r+1)
    let j := (2*m+1 : ℤ)
    let δ := b*c-a*d
    let γ := b*e-a*f
    let K := -2*a*A*δ*γ
    let l := (j : ℝ)+2*A
    let R₀ := l*b^2*c*e-2*a*A*(d*γ+f*δ+d*f*a)
    let R₁ := l*b^2*(c*f+d*e)-2*a*A*d*f*b+2*b^2*(d*B*e+f*C*c)
    let R₂ := b^2*d*f*(l+2*(B+C))
    have A0 : A ≠ 0 := by
      have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast (show p ≤ -1 by omega)
      dsimp [A,halfOrder]
      push_cast
      linarith
    have nK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) ha) A0) hδ) hγ
    have dH := half_order_raise_boundary m p q r hx hU hV hW
    have H : HasMomentPrimitive S x (K*F m p + R₀*F m (p+1) + R₁*F (m+1) (p+1) + R₂*F (m+2) (p+1)) :=
      ⟨_,S.smul_mem (b^2) (hAlg j (p+1)),dH⟩
    have H' : HasMomentPrimitive S x (K*F m p) := by
      simpa only [add_sub_cancel_right] using ((H.sub ((h₂ (hx.imp_right (by omega))).scale R₂)).sub
        ((h₁ (hx.imp_right (by omega))).scale R₁)).sub ((h₀ hx).scale R₀)
    simpa only [← mul_assoc,inv_mul_cancel₀ nK,one_mul] using H'.scale K⁻¹
  · intro m p hp h₀ h₁ hx
    have eqp : halfOrder p = halfOrder (p-1)+1 := by rw [← halfOrder_shift]; congr 1; omega
    have eqx : x^(2*(m+1)) = x^(2*m)*x^2 := by
      rw [← zpow_natCast, ← zpow_add' (m := 2*m) (hx.imp_right (fun hm => Or.inl (by omega)))]
      congr 1
      omega
    have eqF : F m p = a*F m (p-1)+b*F (m+1) (p-1) := by
      dsimp only [F,halfOrderKernel]
      rw [eqp, Real.rpow_add_one hU.ne',eqx]
      ring
    exact eqF ▸ ((h₀ hx).scale a).add ((h₁ (hx.imp_right (by omega))).scale b)

/-- Apply the single-factor reduction in each cyclic binding. It is valid
for any regular real source with distinct, nonzero quadratic roots, once
the three reciprocal radicals with even monomial weights are covered. -/
theorem reduce_three_half_orders {S : Submodule ℝ (ℝ → ℝ)} {a b c d e f x : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hδ : b*c-a*d ≠ 0) (hγ : b*e-a*f ≠ 0) (hθ : d*e-c*f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2)
    (hAlg : ∀ (j p q r : ℤ), (fun t => t^j*(momentRadicand a b t)^(halfOrder p)*
      (momentRadicand c d t)^(halfOrder q)*(momentRadicand e f t)^(halfOrder r)) ∈ S)
    (hBase : ∀ m, (x ≠ 0 ∨ 0 ≤ m) → HasMomentPrimitive S x (halfOrderKernel (a+b*x^2) (c+d*x^2) (e+f*x^2) x m 0 0 0))
    (m p q r : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) : HasMomentPrimitive S x (halfOrderKernel (a+b*x^2) (c+d*x^2) (e+f*x^2) x m p q r) := by
  have nδ : d*a-c*b ≠ 0 := by convert neg_ne_zero.mpr hδ using 1; ring
  have nγ : f*a-e*b ≠ 0 := by convert neg_ne_zero.mpr hγ using 1; ring
  have nθ : f*c-e*d ≠ 0 := by convert neg_ne_zero.mpr hθ using 1; ring
  have rotate (u v w : ℝ) (m p q r : ℤ) :
      halfOrderKernel u v w x m p q r = halfOrderKernel v w u x m q r p := by
    unfold halfOrderKernel
    ac_rfl
  refine reduce_one_half_order ha hδ hγ hU hV hW q r (fun j p => hAlg j p (q+1) (r+1)) ?_ m p hx
  intro m hx
  rw [rotate]
  refine reduce_one_half_order hc hθ nδ hV hW hU r 0 ?_ ?_ m q hx
  · intro j s
    convert hAlg j 1 s (r+1) using 1
    funext t
    ac_rfl
  intro m hx
  rw [rotate]
  refine reduce_one_half_order he nγ nθ hW hU hV 0 0 ?_ ?_ m r hx
  · intro j s
    convert hAlg j 1 1 s using 1
    funext t
    ac_rfl
  intro m hx
  rw [rotate]
  exact hBase m hx

open scoped BigOperators in
/-- Every sign pattern with distinct nonzero roots admits
the written real reductions for even weights and odd half-integer orders.
Use the positive-intercept terminals if all intercepts are positive and
the ordered exterior terminals otherwise. -/
theorem real_three_half_orders (a b : Fin 3 → ℝ) {x : ℝ}
    (ha0 : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, 0 < a i+b i*x^2) (hρ : Function.Injective (fun i => -a i/b i)) :
    let U (t : ℝ) := a 0+b 0*t^2
    let V (t : ℝ) := a 1+b 1*t^2
    let W (t : ℝ) := a 2+b 2*t^2
    let Y (t : ℝ) := ∏ i : Fin 3, Real.sqrt (a i+b i*t^2)
    ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ m p q r : ℤ, (x ≠ 0 ∨ 0 ≤ m) → HasMomentPrimitive
        (Submodule.span ℝ (({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)) ∪
          Set.range (fun v : ℤ × ℤ × ℤ × ℤ => fun t =>
            t^v.1*(U t)^(halfOrder v.2.1)*(V t)^(halfOrder v.2.2.1)*(W t)^(halfOrder v.2.2.2))))
        x (halfOrderKernel (U x) (V x) (W x) x m p q r) := by
  intro U V W Y
  have seeds : ∃ F₀ F₂ F₄ : ℝ → ℝ,
      HasDerivAt F₀ (Y x)⁻¹ x ∧ HasDerivAt F₂ (x^2/Y x) x ∧ HasDerivAt F₄ (x^4/Y x) x ∧
      ∀ j : ℤ, (x ≠ 0 ∨ 0 ≤ j) →
        ∃ H ∈ Submodule.span ℝ ({F₀,F₂,F₄} ∪ Set.range (fun h : ℤ => fun t => t^h*Y t)),
        HasDerivAt H (x^(2*j)/Y x) x := by
    by_cases h : ∃ i, a i < 0
    · obtain ⟨F₀,F₂,F₄,hF,hP,hQ,hSeed⟩ := exterior_even_three_radical_moments a b h ha0 hb hp hρ
      exact ⟨F₀,F₂,F₄,hF,hP,hQ, fun j _ => hSeed j⟩
    · exact positive_even_three_radical_binding a b
        (fun i => lt_of_le_of_ne (le_of_not_gt (fun hi => h ⟨i,hi⟩)) (ha0 i).symm) hb hp hρ
  obtain ⟨F₀,F₂,F₄,hF,hP,hQ,hSeed⟩ := seeds
  have det (i j : Fin 3) (h : i ≠ j) : b i*a j-a i*b j ≠ 0 := by
    intro hd
    apply h (hρ ?_)
    field_simp [hb i,hb j]
    linarith only [hd]
  refine ⟨F₀,F₂,F₄,hF,hP,hQ,?_⟩
  refine reduce_three_half_orders (ha0 0) (ha0 1) (ha0 2)
    (det 0 1 (by decide)) (det 0 2 (by decide)) (det 1 2 (by decide)) (hp 0) (hp 1) (hp 2) ?_ ?_
  · exact fun j p q r => Submodule.subset_span (Or.inr ⟨(j,p,q,r),rfl⟩)
  · intro m hx
    obtain ⟨H,hH,dH⟩ := hSeed m hx
    refine ⟨H, Submodule.span_mono (fun _ h => Or.inl h) hH, ?_⟩
    refine dH.congr_deriv ?_
    have hs (u : ℝ) (hu : 0 < u) : u^(halfOrder 0) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hu.le]
      norm_num [halfOrder]
    simp only [halfOrderKernel,Y,Fin.prod_univ_three,U,V,W,hs _ (hp 0), hs _ (hp 1), hs _ (hp 2),
      div_eq_mul_inv,mul_inv, mul_assoc]

end OSR.RubiExtension.Toolkit
