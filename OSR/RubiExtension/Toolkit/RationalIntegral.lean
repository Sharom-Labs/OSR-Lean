module

public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Toolkit.RationalGerm
public import OSR.RubiExtension.Toolkit.RationalTerminal
import Mathlib.Analysis.Complex.Polynomial.Basic
import OSR.RubiExtension.Toolkit.CubicHermiteReduction

@[expose] public section

/-! # The rational terminal at a regular point

Partial fractions use monic irreducible factors over the ground field.
The real version keeps conjugate pairs together. The complex version uses
logs normalized at the evaluation point, so each argument starts at one.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Polynomial
open scoped Topology
open scoped BigOperators

private theorem polynomial_primitive {K : Type} [NontriviallyNormedField K] [CharZero K]
    (P : Polynomial K) : ∃ F : K → K, ∀ x, HasDerivAt F (P.eval x) x := by
  refine ⟨fun t => ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i*(t^(i+1)/(i+1)), fun x => ?_⟩
  rw [eval_eq_sum_range]
  exact HasDerivAt.fun_sum (u := Finset.range (P.natDegree+1)) fun i _ =>
    (rational_monomial i x).const_mul (P.coeff i)

private theorem rational_integral_of_irreducible_terms {K : Type}
    [NontriviallyNormedField K] [CharZero K] (N D : Polynomial K) {x : K}
    (hx : D.eval x ≠ 0)
    (terminal : ∀ (G P : Polynomial K) (n : ℕ), Irreducible G → G.Monic → G.eval x ≠ 0 →
      P.degree < G.degree → ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (P.eval t / G.eval t^(n+1)) t) :
    ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t / D.eval t) t := by
  classical
  let M := UniqueFactorizationMonoid.normalizedFactors D
  let S := M.toFinset
  let n (G : Polynomial K) := M.count G
  have hD : D ≠ 0 := fun h => hx (by simp [h])
  have hG (G : Polynomial K) (h : G ∈ S) : Irreducible G ∧ G.Monic ∧ G ∣ D :=
    (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp h)
  have hcop : Set.Pairwise ↑S fun i j : Polynomial K => IsCoprime i j := by
    intro i hi j hj hij
    refine ((hG i hi).1.coprime_iff_not_dvd).mpr fun h => hij ?_
    exact eq_of_monic_of_associated (hG i hi).2.1 (hG j hj).2.1
      ((hG i hi).1.associated_of_dvd (hG j hj).1 h)
  have hreg (t : K) (ht : D.eval t ≠ 0) (G : Polynomial K) (h : G ∈ S) : G.eval t ≠ 0 := by
    obtain ⟨Q,hQ⟩ := (hG G h).2.2
    intro he
    apply ht
    rw [hQ,eval_mul,he,zero_mul]
  have hfact := Polynomial.leadingCoeff_mul_prod_normalizedFactors D
  change C D.leadingCoeff * M.prod = D at hfact
  rw [Finset.prod_multiset_count] at hfact
  obtain ⟨Q,P,hP,he⟩ := evaluated_partial_fractions_uniform (G := id)
    (fun G h => (hG G h).2.1) hcop n N
  obtain ⟨F₀,hF₀⟩ := polynomial_primitive Q
  have hF (G : Polynomial K) (i : Fin (n G)) : ∃ F : K → K, G ∈ S →
      ∀ᶠ t in 𝓝 x, HasDerivAt F ((P G i).eval t/G.eval t^(i.val+1)) t := by
    by_cases h : G ∈ S
    · obtain ⟨F,hF⟩ := terminal G (P G i) i (hG G h).1 (hG G h).2.1 (hreg x hx G h) (hP G h i)
      exact ⟨F,fun _ => hF⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose F hF using hF
  have hs : ∀ᶠ t in 𝓝 x, ∀ G ∈ S, ∀ i, HasDerivAt (F G i)
      ((P G i).eval t/G.eval t^(i.val+1)) t := by
    apply (eventually_all_finset S).2
    intro G hG
    simpa only [Finset.mem_univ, true_implies] using
      (eventually_all_finset (Finset.univ : Finset (Fin (n G)))).2 (fun i _ => hF G i hG)
  refine ⟨fun t => (F₀ t + ∑ G ∈ S, ∑ i, F G i t)/D.leadingCoeff, ?_⟩
  filter_upwards [D.continuousAt.eventually_ne hx,hs] with t ht hd
  have hval := congrArg (eval t) hfact
  simp only [eval_mul,eval_C,eval_prod,eval_pow] at hval
  have hsum := HasDerivAt.fun_sum (u := S) fun G h =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd G h i
  apply (((hF₀ t).fun_add hsum).div_const D.leadingCoeff).congr_deriv
  simp only [id_eq] at he
  rw [← he t (hreg t ht), ← hval, div_div]
  congr 1
  exact mul_comm _ _

private theorem rational_linear_shape {K : Type} [NontriviallyNormedField K] {G P : Polynomial K}
    (hG : G.Monic) (hdeg : G.natDegree = 1) (hP : P.degree < G.degree) :
    G = X-C (-G.coeff 0) ∧ P = C (P.coeff 0) := by
  constructor
  · rw [C_neg, sub_neg_eq_add]
    exact hG.eq_X_add_C hdeg
  · apply eq_C_of_natDegree_le_zero
    by_cases h : P = 0
    · simp [h]
    · rw [degree_eq_natDegree hG.ne_zero,hdeg] at hP
      have he := (natDegree_lt_iff_degree_lt h).mpr hP
      omega

private theorem rational_linear_term {K : Type} [NontriviallyNormedField K] [CharZero K]
    {x z c : K} (hx : x ≠ z) (base : ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (t-z)⁻¹ t) (n : ℕ) :
    ∃ F : K → K, ∀ᶠ t in 𝓝 x, HasDerivAt F (c/(t-z)^(n+1)) t := by
  cases n with
  | zero =>
    obtain ⟨F,hF⟩ := base
    refine ⟨fun t => c*F t, hF.mono fun t ht => ?_⟩
    simpa only [zero_add,pow_one,div_eq_mul_inv] using ht.const_mul c
  | succ n =>
    refine ⟨fun t => c*((t-z)⁻¹ ^ (n+1) / (-((n : K)+1))),
      (continuousAt_id.eventually_ne hx).mono fun t ht => ?_⟩
    refine ((rational_higher_pole ht n).const_mul c).congr_deriv ?_
    simp only [inv_pow, div_eq_mul_inv, id_eq]

private theorem real_rational_irreducible_term (G P : Polynomial ℝ) (n : ℕ) {x : ℝ}
    (hi : Irreducible G) (hm : G.Monic) (hx : G.eval x ≠ 0) (hP : P.degree < G.degree) :
    ∃ F : ℝ → ℝ, ∀ᶠ t in 𝓝 x, HasDerivAt F (P.eval t/G.eval t^(n+1)) t := by
  by_cases h : G.natDegree = 1
  · obtain ⟨hG,hPc⟩ := rational_linear_shape hm h hP
    let z := -G.coeff 0
    have hGe : G.eval x = x-z := by
      simpa only [eval_sub,eval_X,eval_C,z] using congrArg (eval x) hG
    have hreg : x ≠ z := sub_ne_zero.mp (hGe ▸ hx)
    rw [hG,hPc]
    simp only [eval_C,eval_sub,eval_X]
    exact rational_linear_term hreg ⟨_, (continuousAt_id.eventually_ne hreg).mono
      fun _ ht => rational_simple_pole_real ht⟩ n
  · have hG₂ : G.natDegree = 2 := by
      have h₁ := hi.natDegree_le_two
      have h₀ : 0 < G.natDegree := by
        simpa only [degree_eq_natDegree hi.ne_zero, Nat.cast_pos] using degree_pos_of_irreducible hi
      omega
    let b := G.coeff 1
    let c := G.coeff 0
    have he (t : ℝ) : G.eval t = (1 : ℝ)*t^2+b*t+c := by
      have hlead := hm.coeff_natDegree
      rw [hG₂] at hlead
      rw [eval_eq_sum_range, hG₂]
      simp [Finset.sum_range_succ,hlead,b,c]
      ring
    have hdisc : b^2 < 4*(1 : ℝ)*c := by
      by_contra! nh
      let v := Real.sqrt (b^2-4*c)
      have hv : v^2 = b^2-4*c := Real.sq_sqrt (by linarith)
      apply hi.not_isRoot_of_natDegree_ne_one h (x := (-b+v)/2)
      change G.eval ((-b+v)/2) = 0
      rw [he]
      linear_combination hv/4
    have hP₁ : P.degree ≤ 1 := by
      rw [degree_eq_natDegree hm.ne_zero,hG₂] at hP
      exact Order.le_of_lt_succ hP
    have hPe := eq_X_add_C_of_degree_le_one hP₁
    obtain ⟨F,hF⟩ := rational_irreducible_quadratic (by norm_num : (1 : ℝ) ≠ 0) hdisc n (P.coeff 1) (P.coeff 0)
    refine ⟨F,.of_forall fun t => (hF t).congr_deriv ?_⟩
    have hPeval : P.eval t = P.coeff 1*t+P.coeff 0 := by
      simpa only [eval_add,eval_mul,eval_C,eval_X] using congrArg (eval t) hPe
    rw [he,hPeval]

/-- Real rational B4 at every point with nonzero denominator. The witness
is a finite sum of polynomial primitives, real logarithms and algebraic
pole terms, and the real quadratic recurrence. No complex splitting is
used for any quadratic in the real partial fractions. -/
theorem real_rational_integral_near (N D : Polynomial ℝ) {x : ℝ} (hx : D.eval x ≠ 0) :
    ∃ F : ℝ → ℝ, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t) t :=
  rational_integral_of_irreducible_terms N D hx fun G P n hi hm hy hP =>
    real_rational_irreducible_term G P n hi hm hy hP

/-- Complex rational B4, using a logarithm with argument one at the
specified point for each simple pole. No principal cut intersects that
point in any of the logarithm arguments. -/
theorem complex_rational_integral_near (N D : Polynomial ℂ) {x : ℂ} (hx : D.eval x ≠ 0) :
    ∃ F : ℂ → ℂ, ∀ᶠ t in 𝓝 x, HasDerivAt F (N.eval t/D.eval t) t := by
  refine rational_integral_of_irreducible_terms N D hx fun G P n hi hm hy hP => ?_
  have hdeg : G.natDegree = 1 := natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hi)
  obtain ⟨hG,hPc⟩ := rational_linear_shape hm hdeg hP
  let z := -G.coeff 0
  have hGe : G.eval x = x-z := by
    simpa only [eval_sub,eval_X,eval_C,z] using congrArg (eval x) hG
  have hreg : x ≠ z := sub_ne_zero.mp (hGe ▸ hy)
  have hsl : (x-z)/(x-z) ∈ Complex.slitPlane := by
    rw [div_self (sub_ne_zero.mpr hreg)]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  rw [hG,hPc]
  simp only [eval_C,eval_sub,eval_X]
  have hc : ContinuousAt (fun t : ℂ => (t-z)/(x-z)) x :=
    (continuousAt_id.sub continuousAt_const).div_const (x-z)
  have he : ∀ᶠ t in 𝓝 x, (t-z)/(x-z) ∈ Complex.slitPlane :=
    hc (Complex.isOpen_slitPlane.mem_nhds hsl)
  exact rational_linear_term hreg ⟨_, he.mono
    fun _ ht => rational_simple_pole_complex hreg ht⟩ n

/-- Pointwise real form of the rational terminal. -/
theorem real_rational_integral (N D : Polynomial ℝ) {x : ℝ} (hx : D.eval x ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F (N.eval x/D.eval x) x :=
  (real_rational_integral_near N D hx).imp fun _ h => h.self_of_nhds

/-- Pointwise complex form of the rational terminal. -/
theorem complex_rational_integral (N D : Polynomial ℂ) {x : ℂ} (hx : D.eval x ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F (N.eval x/D.eval x) x :=
  (complex_rational_integral_near N D hx).imp fun _ h => h.self_of_nhds

/-- One real rational primitive works throughout a neighborhood of the germ. -/
theorem RationalGerm.real_integral_near {x : ℝ} {f : ℝ → ℝ} (h : RationalGerm x f) :
    ∃ F : ℝ → ℝ, ∀ᶠ t in 𝓝 x, HasDerivAt F (f t) t := by
  obtain ⟨N,D,hD,he⟩ := h
  obtain ⟨F,hF⟩ := real_rational_integral_near N D hD
  exact ⟨F,(hF.and he).mono fun _ ⟨hd,h⟩ => hd.congr_deriv h.symm⟩

/-- One choice of complex logarithm anchors works throughout a neighborhood. -/
theorem RationalGerm.complex_integral_near {x : ℂ} {f : ℂ → ℂ} (h : RationalGerm x f) :
    ∃ F : ℂ → ℂ, ∀ᶠ t in 𝓝 x, HasDerivAt F (f t) t := by
  obtain ⟨N,D,hD,he⟩ := h
  obtain ⟨F,hF⟩ := complex_rational_integral_near N D hD
  exact ⟨F,(hF.and he).mono fun _ ⟨hd,h⟩ => hd.congr_deriv h.symm⟩

/-- A regular real rational germ has a primitive from the rational terminal. -/
theorem RationalGerm.real_integral {x : ℝ} {f : ℝ → ℝ} (h : RationalGerm x f) :
    ∃ F : ℝ → ℝ, HasDerivAt F (f x) x := by
  obtain ⟨N,D,hD,he⟩ := h
  rw [he.self_of_nhds]
  exact real_rational_integral N D hD

/-- A regular complex rational germ has a primitive with locally based logs. -/
theorem RationalGerm.complex_integral {x : ℂ} {f : ℂ → ℂ} (h : RationalGerm x f) :
    ∃ F : ℂ → ℂ, HasDerivAt F (f x) x := by
  obtain ⟨N,D,hD,he⟩ := h
  rw [he.self_of_nhds]
  exact complex_rational_integral N D hD

end OSR.RubiExtension.Toolkit
