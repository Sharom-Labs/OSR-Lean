module

public import OSR.Toolkit.Trigonometric
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 4: coefficients, signs, and quotients in trigonometric integrands -/

namespace OSR.Rubi.Section04

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A continuous coefficient of fixed nonzero magnitude has locally constant sign. -/
theorem locally_constant_of_square {q : ℝ → ℝ} {t v : ℝ} (cont : ContinuousAt q t) (nz : q t ≠ 0)
    (sq : ∀ᶠ w in 𝓝 t, q w ^ 2 = v) : ∀ᶠ w in 𝓝 t, q w = q t := by
  have hn : ∀ᶠ w in 𝓝 t, q w + q t ≠ 0 :=
    (cont.add continuousAt_const).eventually_ne (by dsimp; intro heq; apply nz; linarith)
  have st := sq.self_of_nhds
  filter_upwards [sq, hn] with w hw hp
  have h : (q w - q t) * (q w + q t) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def leftFactorOfFirstSummand : Expr → Expr
  | .app2 .add a _ => Toolkit.leftFactorOrZero a
  | _ => .int 0

def leftFactorOfSecondSummand : Expr → Expr
  | .app2 .add _ b => Toolkit.leftFactorOrZero b
  | _ => .int 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rewriting_holds_of_pointwise_eq {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K)
    (F H : Expr) (cs : List Condition)
    (step : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t, Defined I (Function.update env "x" t) F → Defined I (Function.update env "x" t) H ∧ eval I (Function.update env "x" t) H = eval I (Function.update env "x" t) F) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ guards v hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ guards t source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [eval, assignmentWithIntegralValues] using d⟩

theorem mul_zpow_div_zpow_of_eq_mul {K : Type} [Field K] (w y z s : K) (n : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    w*y^n*(s^n)⁻¹ = w*z^n := by
  rw [hy, mul_zpow]
  field_simp [zpow_ne_zero n hs]

theorem ne_zero_of_neg_exponent_of_eq_mul {K : Type} [Field K] {y z s : K} (hs : s ≠ 0)
    (hy : y = z*s) {n : ℤ} (hz : n < 0 → z ≠ 0) : n < 0 → y ≠ 0 := by
  intro hn
  rw [hy]
  exact mul_ne_zero (hz hn) hs

end

section
open OSR OSR.Calculus Filter Topology

def leftFactorOfFirstSummandOrZero : Expr → Expr
  | .app2 .add a _ => Toolkit.leftFactorOrZero a
  | _ => .int 0

def leftFactorOfSecondSummandOrZero : Expr → Expr
  | .app2 .add _ b => Toolkit.leftFactorOrZero b
  | _ => .int 0

def innerLeftFactorOfSecondSummand : Expr → Expr
  | .app2 .add _ (.app2 .mul _ (.app2 .mul k _)) => k
  | _ => .int 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem zpow_mul_zpow_distribute_factor {K : Type} [Field K] (g u z w : K) (m n p : ℤ)
    (hu : u ≠ 0) (hn : n<0 → g≠0) (hpn : p<n → g≠0) :
    g^n*((g*u)^(p+(-n))*w^m*(z*u)^n) = (g*u)^p*w^m*z^n := by
  have split : g^(p+(-n))*g^n=g^p := by
    by_cases h:g=0
    · have h1 : 0 ≤ n := by by_contra! h'; exact hn h' h
      have h2 : 0 ≤ p-n := by by_contra! h'; exact hpn (by omega) h
      lift n to ℕ using h1 with k
      obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le h2
      have had : p+(-(k:ℤ))=(j:ℤ) := by omega
      have pp : p=↑(j+k:ℕ) := by omega
      rw [had,pp,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
    · rw [← zpow_add₀ h];congr 1;omega
  have usplit : u^(p+(-n))*u^n = u^p := by rw [← zpow_add₀ hu]; congr 1; omega
  simp only [mul_zpow]
  linear_combination w^m*z^n*u^(p+(-n))*u^n*split + w^m*z^n*g^p*usplit

end

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Over ℝ, a power of `g u⁻¹` is defined whenever the power of `g u` is. -/
theorem real_powDefined_mul_inv {g u p : ℝ} (h : PowerExtension.real.powDefined (g * u) p) :
    PowerExtension.real.powDefined (g * u⁻¹) p := by
  have h0 : g * u ≠ 0 := PowerDerivativeLaws.real.ne_zero _ _ h
  have hu : u ≠ 0 := right_ne_zero_of_mul h0
  rcases h with h | ⟨-, hk⟩
  · refine Or.inl ?_
    have e : g * u⁻¹ = g * u * (u⁻¹) ^ 2 := by field_simp
    rw [e]
    exact mul_pos h (by positivity)
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h0) (inv_ne_zero hu), hk⟩

/-- The product `(g u)^p (h u⁻¹)^p` is locally constant. -/
theorem hasDerivAt_real_pow_mul_pow_inv_zero {u : ℝ → ℝ} {u' t g h p : ℝ} (hu : HasDerivAt u u' t)
    (h1 : PowerExtension.real.powDefined (g * u t) p) (h2 : PowerExtension.real.powDefined (h * (u t)⁻¹) p) :
    HasDerivAt (fun v => PowerExtension.real.pow (g * u v) p * PowerExtension.real.pow (h * (u v)⁻¹) p) 0 t :=
      by
  have K := PowerDerivativeLaws.real
  have n1 := K.ne_zero _ _ h1
  have n2 := K.ne_zero _ _ h2
  have u0 : u t ≠ 0 := right_ne_zero_of_mul n1
  have g0 : g ≠ 0 := left_ne_zero_of_mul n1
  have h0 : h ≠ 0 := left_ne_zero_of_mul n2
  refine ((K.hasDerivAt_comp_div (f := fun v => g * u v) h1 (hu.const_mul g)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => h * (u v)⁻¹) h2 ((hu.fun_inv u0).const_mul h))).congr_deriv
      ?_
  field_simp
  ring

theorem hasDerivAt_mul_of_hasDerivAt_zero {C F : ℝ → ℝ} {t j r : ℝ} (hC : HasDerivAt C 0 t)
    (hF : HasDerivAt F j t) (e : C t * j = r) : HasDerivAt (fun v => C v * F v) r t :=
  (hC.fun_mul hF).congr_deriv (by rw [← e]; ring)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `u^(2k) = (u^2)^k` for real `u` and an integer `k`. -/
theorem rpow_two_mul_intCast (u : ℝ) (k : ℤ) : u ^ (2 * (k : ℝ)) = (u ^ 2) ^ (k : ℝ) := by
  rw [show 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, zpow_mul]
  norm_num

end

end OSR.Rubi.Section04
