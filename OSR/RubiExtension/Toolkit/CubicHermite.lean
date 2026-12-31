module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Hermite steps for a cubic radical

The derivative identities work over either field and do not split a polynomial
factor into linear factors. The coprimality hypotheses are on polynomial
coefficients, not on a choice of roots.
-/
namespace OSR.RubiExtension.Toolkit

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

/-- If `Y² = P`, removing the derivative of `H Y` from a coefficient of
`dx / Y` subtracts `P H′ + P′ H/2`. -/
theorem hermite_deriv {Y H : K → K} {x p p' h' : K}
    (hy : HasDerivAt Y (p' / (2 * Y x)) x) (hh : HasDerivAt H h' x)
    (hs : Y x ^ 2 = p) (hY : Y x ≠ 0) :
    HasDerivAt (fun t => H t * Y t) ((p*h' + p'*H x/2)/Y x) x := by
  convert hh.fun_mul hy using 1
  field_simp
  rw [hs]
  ring

/-- Denominator `G^(n+1)` after subtracting a term with denominator `G^n`.
At a nonbranch factor the numerator modulo `G` is `−n P G′ H`. -/
theorem hermite_nonbranch {Y H G : K → K} {x p p' h' g' : K} (n : ℕ)
    (hy : HasDerivAt Y (p' / (2 * Y x)) x) (hh : HasDerivAt H h' x)
    (hg : HasDerivAt G g' x) (hs : Y x ^ 2 = p) (hY : Y x ≠ 0) (hG : G x ≠ 0) :
    HasDerivAt (fun t => H t / G t ^ n * Y t)
      ((p * G x * h' - n * p * g' * H x + p' * G x * H x / 2) /
        G x ^ (n+1) / Y x) x := by
  obtain ⟨k, hk⟩ : ∃ k : K, HasDerivAt (fun t => H t / G t ^ n) k x :=
    ⟨_, hh.fun_div (hg.fun_pow n) (pow_ne_zero _ hG)⟩
  have he : k = (G x * h' - n * g' * H x) / G x ^ (n+1) := by
    cases n with
    | zero => exact (hk.unique (by simpa using hh)).trans (by simp [hG])
    | succ n =>
      have h := hk.unique (hh.fun_div (hg.fun_pow (n+1)) (pow_ne_zero _ hG))
      rw [h, Nat.succ_sub_one, pow_succ (G x) (n+1), pow_succ (G x) n]
      field_simp [hG]
      <;> ring
  convert hermite_deriv hy hk hs hY using 1
  rw [he, pow_succ (G x) n]
  field_simp [hG]
  <;> ring

/-- At a branch factor `G`, write `P = G S`. The top numerator of the
same-order subtraction reduces modulo `G` to `(1/2−n) S G′ H`. -/
theorem hermite_branch {Y H G : K → K} {x s p' h' g' : K} (n : ℕ)
    (hy : HasDerivAt Y (p' / (2 * Y x)) x) (hh : HasDerivAt H h' x)
    (hg : HasDerivAt G g' x) (hs : Y x ^ 2 = G x * s) (hY : Y x ≠ 0) (hG : G x ≠ 0) :
    HasDerivAt (fun t => H t / G t ^ n * Y t)
      ((s * (G x * h' - n * g' * H x) + p' * H x / 2) / G x ^ n / Y x) x := by
  convert hermite_nonbranch n hy hh hg hs hY hG using 1
  rw [pow_succ (G x) n]
  field_simp [hG]
  <;> ring

/-- Solve the top numerator by a Bézout inverse modulo the full factor.
In particular, this does not require a real irreducible quadratic to split. -/
theorem hermite_numerator {G M : Polynomial K} (h : IsCoprime M G) (N : Polynomial K) :
    ∃ H W : Polynomial K, N - M * H = G * W := by
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨A*N, B*N, ?_⟩
  linear_combination -N * hAB

/-- At a branch factor, the squarefree assumption supplies the inverse of
`S G′` modulo `G`, even when `G` is irreducible of degree two. -/
theorem hermite_branch_coprime {G S : Polynomial K} (hP : Squarefree (G * S)) :
    IsCoprime (S * G.derivative) G := by
  have h := ((Polynomial.separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hP)).of_mul_left_left
  rw [Polynomial.derivative_mul] at h
  obtain ⟨A, B, hab⟩ := h
  refine ⟨B, A + B * S.derivative, ?_⟩
  linear_combination hab

/-- The exact cancellation condition for branch-pole subtraction, as a
polynomial identity rather than a choice of a root or a split denominator. -/
theorem hermite_branch_cancel {G S : Polynomial K} (hP : Squarefree (G * S))
    {c : K} (hc : c ≠ 0) (N : Polynomial K) :
    ∃ H W : Polynomial K, N - Polynomial.C c * (S * G.derivative) * H = G * W := by
  apply hermite_numerator
  apply IsCoprime.mul_left _ (hermite_branch_coprime hP)
  refine ⟨Polynomial.C c⁻¹, 0, ?_⟩
  rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

/-- The top numerator at a nonbranch factor has an inverse modulo that full
factor if the radical and that factor are coprime. -/
theorem hermite_nonbranch_cancel {G P : Polynomial K} (hG : Squarefree G)
    (hP : IsCoprime P G) {c : K} (hc : c ≠ 0) (N : Polynomial K) :
    ∃ H W : Polynomial K, N - Polynomial.C c * (P * G.derivative) * H = G * W := by
  apply hermite_numerator
  apply IsCoprime.mul_left _ (hP.mul_left ((Polynomial.separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hG)).symm)
  refine ⟨Polynomial.C c⁻¹, 0, ?_⟩
  rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

/-- Choose the numerator of smaller degree than the full pole factor. This
is the only polynomial remainder needed in each finite-pole step. -/
theorem hermite_reduced_numerator {G M : Polynomial K} (hg : G.Monic)
    (h : IsCoprime M G) (N : Polynomial K) :
    ∃ H W : Polynomial K, H.degree < G.degree ∧ N - M * H = G * W := by
  obtain ⟨H, W, hW⟩ := hermite_numerator h N
  refine ⟨H %ₘ G, W + M * (H /ₘ G), Polynomial.degree_modByMonic_lt _ hg, ?_⟩
  have hh := Polynomial.modByMonic_add_div H G
  linear_combination hW - M * hh

/-- Removing the derivative of a monomial times the cubic root: the top
coefficient is `(n + 3/2) q₃`, so no resonance test on source orders is needed. -/
theorem hermite_cubic_monomial {Y : K → K} {x q₀ q₁ q₂ q₃ : K} (n : ℕ)
    (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x) :
    HasDerivAt (fun t => t^n * Y t)
      ((q₀*n*x^(n-1) + q₁*((n : K)+1/2)*x^n + q₂*((n : K)+1)*x^(n+1) +
        q₃*((n : K)+3/2)*x^(n+2))/Y x) x := by
  refine (hermite_deriv hy ((hasDerivAt_id x).fun_pow n) hs hY).congr_deriv ?_
  congr 1
  simp only [id_eq, mul_one]
  cases n with
  | zero => norm_num; ring
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

/-- The branch recurrence as an order-lowering residual, with a single
polynomial certificate. Here `n+1` is the input pole order. -/
theorem hermite_branch_step {Y : K → K} {G S N H W : Polynomial K} {x : K} (n : ℕ)
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = (G*S).eval x)
    (hdy : HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x)
    (hW : N - Polynomial.C (1/2-(n+1 : ℕ) : K) * (S*G.derivative)*H = G*W) :
    HasDerivAt (fun t => H.eval t / G.eval t ^ (n+1) * Y t)
      (N.eval x / G.eval x ^ (n+1) / Y x -
        (W.eval x-S.eval x*H.derivative.eval x-S.derivative.eval x*H.eval x/2) /
          G.eval x ^ n / Y x) x := by
  simp only [Polynomial.eval_mul] at hs
  refine (hermite_branch (n+1) hdy (H.hasDerivAt x) (G.hasDerivAt x) hs hy hg).congr_deriv ?_
  have h := congrArg (Polynomial.eval x) hW
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    pow_succ (G.eval x) n]
  field_simp [hg, hy]
  push_cast at h ⊢
  linear_combination -2*h

/-- The nonbranch recurrence keeps the factor whole and lowers order from
`n+1` to `n` whenever the top-numerator certificate is supplied. -/
theorem hermite_nonbranch_step {Y : K → K} {P G N H W : Polynomial K} {x : K} (n : ℕ)
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = P.eval x)
    (hdy : HasDerivAt Y (P.derivative.eval x / (2*Y x)) x)
    (hW : N - Polynomial.C (-(n : K))*(P*G.derivative)*H = G*W) :
    HasDerivAt (fun t => H.eval t / G.eval t ^ n * Y t)
      (N.eval x / G.eval x ^ (n+1) / Y x -
        (W.eval x-P.eval x*H.derivative.eval x-P.derivative.eval x*H.eval x/2) /
          G.eval x ^ n / Y x) x := by
  refine (hermite_nonbranch n hdy (H.hasDerivAt x) (G.hasDerivAt x) hs hy hg).congr_deriv ?_
  have h := congrArg (Polynomial.eval x) hW
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [pow_succ (G.eval x) n]
  field_simp [hg, hy]
  linear_combination -2*h

/-- Invert the linear remainder by multiplying by its conjugate in the
quadratic quotient. This lets a rule use `PolynomialRemainder`, without a
polynomial extended-gcd procedure or a pair of complex roots. -/
theorem quadratic_remainder_adjugate {R : Type*} [CommRing R] (a b u v x : R) :
    (u+v*x)*(u-b*v-v*x) = u^2-b*u*v+a*v^2-v^2*(x^2+b*x+a) := by ring

/-- The conjugate multiplier has strictly positive norm when the monic real
quadratic is irreducible and the linear remainder is not zero. -/
theorem quadratic_remainder_norm_pos {a b u v : ℝ} (hab : b^2 < 4*a)
    (hm : u ≠ 0 ∨ v ≠ 0) : 0 < u^2-b*u*v+a*v^2 := by
  by_cases hv : v = 0
  · rw [hv]
    simpa using sq_pos_of_ne_zero (hm.resolve_right (not_not.mpr hv))
  · have h := mul_pos (sub_pos.mpr hab) (sq_pos_of_ne_zero hv)
    nlinarith [sq_nonneg (2*u-b*v)]

/-- Compute the Hermite numerator using a single remainder modulo the
whole quadratic. `u` and `v` are the coefficients of the remainder of
`M`, including the scalar from the order being lowered. -/
theorem quadratic_hermite_certificate {a b u v : K} {M N T : Polynomial K}
    (hM : M = Polynomial.C u + Polynomial.C v * Polynomial.X +
      (Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a) * T)
    (hn : u^2-b*u*v+a*v^2 ≠ 0) :
    let G : Polynomial K := Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a
    let A := Polynomial.C ((u^2-b*u*v+a*v^2)⁻¹) *
      (Polynomial.C u - Polynomial.C b * Polynomial.C v - Polynomial.C v * Polynomial.X)
    let H := (A*N) %ₘ G
    ∃ W : Polynomial K, N - M*H = G*W := by
  dsimp only
  let G : Polynomial K := Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a
  let L : Polynomial K := Polynomial.C u - Polynomial.C b * Polynomial.C v -
    Polynomial.C v * Polynomial.X
  let d := u^2-b*u*v+a*v^2
  let A := Polynomial.C d⁻¹ * L
  change ∃ W : Polynomial K, N - M*((A*N) %ₘ G) = G*W
  have hadj : (Polynomial.C u + Polynomial.C v * Polynomial.X) * L =
      Polynomial.C d - Polynomial.C v ^ 2 * G := by
    dsimp [L,G,d]
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  have ha : M*A = 1 + G*(Polynomial.C d⁻¹ * (T*L-Polynomial.C v^2)) := by
    have hd : Polynomial.C d⁻¹ * (Polynomial.C d : Polynomial K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hn, map_one]
    change M = _ + G*T at hM
    rw [hM, show A = Polynomial.C d⁻¹ * L from rfl]
    linear_combination Polynomial.C d⁻¹ * hadj + hd
  refine ⟨M*((A*N) /ₘ G) - Polynomial.C d⁻¹*(T*L-Polynomial.C v^2)*N, ?_⟩
  linear_combination -M * (Polynomial.modByMonic_add_div (A*N) G) - N*ha

/-- Apply the quadratic remainder formula to the branch-pole recurrence. -/
theorem hermite_quadratic_branch_step {Y : K → K} {a b u v x : K}
    {S N T : Polynomial K} (n : ℕ)
    {G : Polynomial K}
    (hG : G = Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a)
    (hM : Polynomial.C (1/2-(n+1 : ℕ) : K) * (S*G.derivative) =
      Polynomial.C u + Polynomial.C v * Polynomial.X + G*T)
    (hn : u^2-b*u*v+a*v^2 ≠ 0) (hg : G.eval x ≠ 0) (hy : Y x ≠ 0)
    (hs : Y x ^ 2 = (G*S).eval x)
    (hdy : HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x) :
    let A := Polynomial.C ((u^2-b*u*v+a*v^2)⁻¹) *
      (Polynomial.C u - Polynomial.C b * Polynomial.C v - Polynomial.C v * Polynomial.X)
    let H := (A*N) %ₘ G
    ∃ R : Polynomial K, HasDerivAt (fun t => H.eval t / G.eval t ^ (n+1) * Y t)
      (N.eval x / G.eval x ^ (n+1) / Y x - R.eval x / G.eval x ^ n / Y x) x := by
  subst G
  obtain ⟨W, hW⟩ := quadratic_hermite_certificate (N := N) hM hn
  dsimp only at hW ⊢
  let H := (Polynomial.C ((u^2-b*u*v+a*v^2)⁻¹) *
      (Polynomial.C u - Polynomial.C b * Polynomial.C v - Polynomial.C v * Polynomial.X)*N) %ₘ
    (Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a)
  refine ⟨W - S*H.derivative - Polynomial.C (1/2 : K)*S.derivative*H, ?_⟩
  refine (hermite_branch_step n hg hy hs hdy hW).congr_deriv ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  change N.eval x / _ / Y x - (W.eval x - S.eval x*H.derivative.eval x -
    S.derivative.eval x*H.eval x/2) / _ / Y x = _
  ring

/-- With an irreducible real quadratic, the adjugate norm is nonzero
for any nonzero cofactor of degree at most one. -/
theorem real_linear_quadratic_hermite_norm {a b d e k : ℝ}
    (hab : b^2 < 4*a) (hS : d ≠ 0 ∨ e ≠ 0) (hk : k ≠ 0) :
    let u := k*(d*b-2*e*a)
    let v := k*(2*d-e*b)
    0 < u^2-b*u*v+a*v^2 := by
  intro u v
  apply quadratic_remainder_norm_pos hab
  by_contra h
  push Not at h
  have hu := (mul_eq_zero.mp h.1).resolve_left hk
  have hv := (mul_eq_zero.mp h.2).resolve_left hk
  have h' : e*(b^2-4*a) = 0 := by linear_combination 2*hu - b*hv
  have he : e = 0 := (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab.ne)
  have hd : d = 0 := by rw [he] at hv; linarith only [hv]
  exact hS.elim (fun h => h hd) (fun h => h he)

/-- Remainder of the top multiplier at the whole quadratic branch. -/
theorem linear_quadratic_hermite_remainder {a b d e k : K} :
    let G : Polynomial K := Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C a
    let S : Polynomial K := Polynomial.C d + Polynomial.C e * Polynomial.X
    Polynomial.C k * (S*G.derivative) =
      Polynomial.C (k*(d*b-2*e*a)) + Polynomial.C (k*(2*d-e*b))*Polynomial.X +
        G*Polynomial.C (2*k*e) := by
  dsimp only
  simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_C_mul, Polynomial.derivative_C, zero_add, add_zero, mul_one,
    pow_one, map_mul, map_sub, map_natCast, map_ofNat]
  ring

theorem hermite_nonbranch_certificate {P G N : Polynomial K} (n : ℕ)
    (hn : n ≠ 0) (hG : G.Monic) (hSq : Squarefree G) (hP : IsCoprime P G) :
    ∃ H W : Polynomial K, H.degree < G.degree ∧ N - Polynomial.C (-(n : K))*(P*G.derivative)*H = G*W := by
  let c : K := -(n : K)
  have hc : c ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  have hu : IsCoprime (Polynomial.C c) G := by
    refine ⟨Polynomial.C c⁻¹, 0, ?_⟩
    rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hprime := ((Polynomial.separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hSq)).symm
  obtain ⟨H, W, hdeg, hW⟩ := hermite_reduced_numerator hG (hu.mul_left (hP.mul_left hprime)) N
  exact ⟨H, W, hdeg, hW⟩

theorem hermite_branch_certificate {G S N : Polynomial K} (n : ℕ)
    (hG : G.Monic) (hP : Squarefree (G*S)) :
    ∃ H W : Polynomial K, H.degree < G.degree ∧ N - Polynomial.C (1/2-(n+1 : ℕ) : K) * (S*G.derivative)*H = G*W := by
  let c : K := 1/2-(n+1 : ℕ)
  have hc : c ≠ 0 := by
    intro h
    have he : ((2*n+1 : ℕ) : K) = 0 := by
      dsimp [c] at h
      push_cast at h ⊢
      linear_combination -2*h
    exact (Nat.succ_ne_zero (2*n)) (Nat.cast_eq_zero.mp he)
  have hu : IsCoprime (Polynomial.C c) G := by
    refine ⟨Polynomial.C c⁻¹, 0, ?_⟩
    rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  obtain ⟨H, W, hdeg, hW⟩ := hermite_reduced_numerator hG
    (hu.mul_left (hermite_branch_coprime hP)) N
  exact ⟨H, W, hdeg, hW⟩

/-- Existence of the reducing term for every order at a monic branch factor
of a squarefree radical. The numerator degree does not grow beyond the
factor; there is no need to extend the coefficient field. -/
theorem exists_hermite_branch_step {Y : K → K} {G S N : Polynomial K} {x : K} (n : ℕ)
    (hG : G.Monic) (hP : Squarefree (G*S))
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = (G*S).eval x)
    (hdy : HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x) :
    ∃ H W : Polynomial K, H.degree < G.degree ∧
      HasDerivAt (fun t => H.eval t / G.eval t ^ (n+1) * Y t)
        (N.eval x / G.eval x ^ (n+1) / Y x -
          (W.eval x-S.eval x*H.derivative.eval x-S.derivative.eval x*H.eval x/2) /
            G.eval x ^ n / Y x) x := by
  obtain ⟨H, W, hdeg, hW⟩ := hermite_branch_certificate (N := N) n hG hP
  exact ⟨H, W, hdeg, hermite_branch_step n hg hy hs hdy hW⟩

/-- The corresponding nonbranch step; `n = 0` is the retained simple pole,
not a failed reduction of a regular higher-order pole. -/
theorem exists_hermite_nonbranch_step {Y : K → K} {P G N : Polynomial K} {x : K} (n : ℕ)
    (hn : n ≠ 0) (hG : G.Monic) (hSq : Squarefree G) (hP : IsCoprime P G)
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = P.eval x)
    (hdy : HasDerivAt Y (P.derivative.eval x / (2*Y x)) x) :
    ∃ H W : Polynomial K, H.degree < G.degree ∧
      HasDerivAt (fun t => H.eval t / G.eval t ^ n * Y t)
        (N.eval x / G.eval x ^ (n+1) / Y x -
          (W.eval x-P.eval x*H.derivative.eval x-P.derivative.eval x*H.eval x/2) /
            G.eval x ^ n / Y x) x := by
  obtain ⟨H, W, hdeg, hW⟩ := hermite_nonbranch_certificate (N := N) n hn hG hSq hP
  exact ⟨H, W, hdeg, hermite_nonbranch_step n hg hy hs hdy hW⟩

end OSR.RubiExtension.Toolkit
