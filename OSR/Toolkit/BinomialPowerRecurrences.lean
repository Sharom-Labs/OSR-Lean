module

public import OSR.FractionalPower.Toolkit
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Derivatives of products of powers of binomials, and the recurrences they give. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

/-- Derivative of the explicit factor occurring in the four distinct recurrences.
The premises admit zero bases whenever the original powers allow them. -/
theorem hasDerivAt_monomial_mul_two_binomial_zpow {a b c d g t : ℝ} {r n p q : ℤ}
    (ht : t ≠ 0 ∨ 0 ≤ n) (hs : r < 0 → g*t ≠ 0)
    (hu : p < 0 → a+b*t^n ≠ 0) (hv : q < 0 → c+d*t^n ≠ 0) :
    HasDerivAt (fun w : ℝ => (g*w)^(r+1) * (a+b*w^n)^(p+1) * (c+d*w^n)^(q+1))
      (g*(g*t)^r*(a+b*t^n)^p*(c+d*t^n)^q *
        (((r:ℝ)+1)*(a+b*t^n)*(c+d*t^n) + (n:ℝ)*t^n *
          (b*((p:ℝ)+1)*(c+d*t^n) + d*((q:ℝ)+1)*(a+b*t^n)))) t := by
  have hS : HasDerivAt (fun w : ℝ => g*w) g t := by simpa using (hasDerivAt_id t).const_mul g
  have hY := hasDerivAt_zpow n t ht
  have hU := (hY.const_mul b).const_add a
  have hV := (hY.const_mul d).const_add c
  have hSp := (hasDerivAt_zpow (r+1) (g*t) (by by_cases h : r < 0 <;> grind)).comp t hS
  have hUp := (hasDerivAt_zpow (p+1) (a+b*t^n) (by by_cases h : p < 0 <;> grind)).comp t hU
  have hVp := (hasDerivAt_zpow (q+1) (c+d*t^n) (by by_cases h : q < 0 <;> grind)).comp t hV
  apply (hSp.mul hUp |>.mul hVp).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one, real_zpow_add_one_of_neg_imp_ne_zero hs,
    real_zpow_add_one_of_neg_imp_ne_zero hu, real_zpow_add_one_of_neg_imp_ne_zero hv]
  have hpow := Toolkit.intCast_mul_zpow_sub_one_mul t n
  generalize t^(n-1) = T at *
  generalize t^n = Y at *
  generalize (g*t)^r = S
  generalize (a+b*Y)^p = P
  generalize (c+d*Y)^q = Q
  linear_combination g*S*P*Q*(b*((p:ℝ)+1)*(c+d*Y)+d*((q:ℝ)+1)*(a+b*Y))*hpow

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

omit [CharZero K] in
theorem hasDerivAt_mul_quadratic_zpow_of_coefficient_relation (a b c d t : K) (j : ℤ)
    (a0 : a≠0) (rel : a*d=b*c*(2*(j:K)+3))
    (active : j<0 → a+b*t^2≠0) :
    HasDerivAt (fun z => c*z*(a+b*z^2)^(j+1)*a⁻¹) ((a+b*t^2)^j*(c+d*t^2)) t := by
  let Q := a+b*t^2
  have within : Q≠0 ∨ 0≤j+1 := by
    by_cases hj : j<0
    · exact Or.inl (active hj)
    · exact Or.inr (by omega)
  have extend : Q^(j+1)=Q^j*Q := by
    by_cases h : Q=0
    · have nj : 0≤j := by by_contra! hneg; exact active hneg h
      lift j to ℕ using nj
      rw [←Int.natCast_one,←Int.natCast_add,zpow_natCast,zpow_natCast,pow_succ]
    · exact zpow_add_one₀ h j
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have step := (hasDerivAt_zpow (j+1) Q within).comp t quad
  have res := ((((hasDerivAt_id' t).const_mul c).mul step).mul_const a⁻¹)
  apply res.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change ((c*Q^(j+1)+c*t*((↑j+1)*Q^j*(b*(2*t))))*a⁻¹)=Q^j*(c+d*t^2)
  rw [extend]
  field_simp [a0]
  dsimp [Q]
  linear_combination -(a+b*t^2)^j*t^2*(rel)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_quadratic_binomial {K : Type} [NontriviallyNormedField K] (a b t : K) :
    HasDerivAt (fun z : K => a+b*z^2) (b*(2*t)) t := by
  simpa using (((hasDerivAt_id' t).pow 2).const_mul b).const_add a

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem hasDerivAt_quadratic_zpow_reduction {K : Type} [NontriviallyNormedField K] [CharZero K] (a b c d t : K) (j : ℤ) (hb : b≠0) (den : 2*(j:K)+3≠0)
    (ok : j<0 → a+b*t^2≠0) (F : K → K) (s : HasDerivAt F ((a+b*t^2)^j) t) :
    HasDerivAt (fun z => d*z*(a+b*z^2)^(j+1)*(b*(2*(j:K)+3))⁻¹ +
      (-1)*((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹*F z))
      ((a+b*t^2)^j*(c+d*t^2)) t := by
  have adm : a+b*t^2≠0 ∨ 0≤j+1 := by by_cases h : j<0; exact Or.inl (ok h); exact Or.inr (by omega)
  have Q := (hasDerivAt_zpow (j+1) _ adm).comp t (hasDerivAt_quadratic_binomial a b t)
  apply (((((hasDerivAt_id' t).const_mul d).mul Q).mul_const (b*(2*(j:K)+3))⁻¹).add
    ((s.const_mul ((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹)).const_mul (-1))).congr_deriv
  have next : (a+b*t^2)^(j+1)=(a+b*t^2)^j*(a+b*t^2) := by
    by_cases hz : a+b*t^2=0
    · have h : 0≤j := by by_contra! h; exact ok h hz
      simp [hz,zero_zpow (j+1) (by omega)]
    · exact zpow_add_one₀ hz _
  reduceSlope [mul_one,Int.add_sub_cancel,Int.cast_add,Int.cast_one,next]
  generalize hZ : 2*(j:K)+3=Z at den ⊢
  field_simp [hb,den]
  rw [← hZ]
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR.Toolkit

theorem hasDerivAt_real_zpow_succ {u : ℝ → ℝ} {D t : ℝ} (j : ℤ)
    (du : HasDerivAt u D t) (hd : j<0 → u t ≠ 0) :
    HasDerivAt (fun x => u x ^ (j+1)) (((j:ℝ)+1)*u t^j*D) t := by
  have good : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (hd h)
    · exact Or.inr (by omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_one,add_sub_cancel_right] using
    (hasDerivAt_zpow (j+1) (u t) good).comp t du

/-- Differentiate the explicit term plus any residual primitive. The input
power domains are retained, including zero bases with nonnegative exponents. -/
theorem hasDerivAt_quadratic_binomial_powers_recurrence (a b c d e f g t : ℝ) (m p q : ℤ) (H : ℝ → ℝ)
    (ha : a≠0) (hg : g≠0) (hdet : b*c-a*d≠0) (hp : (p:ℝ)+1≠0)
    (hm : m<0 → g*t≠0) (hA : p<0 → a+b*t^2≠0) (hC : q<0 → c+d*t^2≠0)
    (hr : HasDerivAt H ((g*t)^m*(a+b*t^2)^(p+1)*(c+d*t^2)^q*
        (c*(b*e-a*f)*((m:ℝ)+1) + e*2*(b*c-a*d)*((p:ℝ)+1) +
        d*(b*e-a*f)*((m:ℝ)+2*((p:ℝ)+(q:ℝ)+2)+1)*t^2)) t) :
    HasDerivAt (fun x => -(b*e-a*f)*(g*x)^(m+1)*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*
        (a*g*2*(b*c-a*d)*((p:ℝ)+1))⁻¹ + (a*2*(b*c-a*d)*((p:ℝ)+1))⁻¹*H x)
      ((g*t)^m*(a+b*t^2)^p*(c+d*t^2)^q*(e+f*t^2)) t := by
  have lin : HasDerivAt (fun x : ℝ => g*x) g t := by simpa using (hasDerivAt_id' t).const_mul g
  have dL := hasDerivAt_real_zpow_succ m lin hm
  have dA := hasDerivAt_real_zpow_succ p (Toolkit.hasDerivAt_real_even_quadratic a b t) hA
  have dC := hasDerivAt_real_zpow_succ q (Toolkit.hasDerivAt_real_even_quadratic c d t) hC
  apply (((((dL.const_mul (-(b*e-a*f))).mul dA).mul dC).mul_const _).add (hr.const_mul _)).congr_deriv
  simp only [Pi.mul_apply, zpow_succ_eq_mul (g*t) m hm, zpow_succ_eq_mul (a+b*t^2) p hA, zpow_succ_eq_mul (c+d*t^2) q hC]
  field_simp
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem square_substitution_integrand_factor (b t w : K) (j p : ℤ) (good : b≠0 ∨ j=0) (avoid : 2*j+1<0 → t≠0) :
  (2*b^j)⁻¹ * (((b*t^2)^(p+j)*w)*(2*t)) = t^(2*j+1) * (b*t^2)^p * w := by
  rcases good with b0|rfl
  · by_cases nt : t=0
    · have h : 0<2*j+1 := by
        by_contra! h
        exact avoid (by omega) nt
      rw [nt,zero_zpow _ (by omega : 2*j+1≠0)];ring
    · have bt := mul_ne_zero b0 (pow_ne_zero 2 nt)
      rw [zpow_add₀ bt, mul_zpow b (t^2) j, ←sq_zpow_mul_self j t avoid]
      field_simp [zpow_ne_zero j b0]
  · simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Polynomial identity used by the integration-by-parts rule. -/
theorem three_linear_powers_reduction_identity {K : Type} [CommRing K]
    (a b c d e f n p x : K) :
    b * (b * (c + d * x) * (e + f * x) +
      (a + b * x) * d * (n + 1) * (e + f * x) +
      (a + b * x) * f * (p + 1) * (c + d * x)) +
      (a ^ 2 * d * f * (n + p + 3) -
        b * (b * c * e + a * (d * e * (n + 1) + c * f * (p + 1))) +
        b * (a * d * f * (n + p + 4) -
          b * (d * e * (n + 2) + c * f * (p + 2))) * x) =
      d * f * (n + p + 3) * (a + b * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_binomial_pow_of_scaled_variable {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c n p t : 𝕜} (hn : P.powDefined (c * t) n)
    (hp : P.powDefined (a + b * P.pow (c * t) n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow (c * v) n) p) (p * P.pow (a + b * P.pow (c * t) n) p *
      (b * (n * c * P.pow (c * t) n / (c * t))) / (a + b * P.pow (c * t) n)) t :=
  K.hasDerivAt_comp_div (f := fun v => a + b * P.pow (c * v) n) hp
    (((K.hasDerivAt_const_mul_pow_div hn).const_mul b).const_add a)

end

end OSR.Toolkit
