module

public import OSR.RubiExtension.Toolkit.LegendreReal
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.CubicHermiteReduction
import OSR.RubiExtension.Toolkit.RealCubicResiduals

@[expose] public section

/-! # Real sign charts for the entire split-cubic remainder

The chart is chosen at a regular evaluation point and is held fixed when
taking the derivative. The only third-kind terms are simple nonbranch poles.
-/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads
open scoped BigOperators

/-- Bounded positive interval: the branch endpoints `a,b` give an affine
sine-squared coordinate. -/
noncomputable def boundedCubicPrimitive {ι : Type*} (s : Finset ι) (ρ C : ι → ℝ)
    (a b c x Y A B : ℝ) (t : ℝ) : ℝ :=
  let U (v : ℝ) := (v-a)/(b-a)
  let k := (b-a)/(c-a)
  let S := realLegendreRoot k (U x)/((b-a)⁻¹*Y)
  let φ := realAmplitude (U t)
  S*(2*(A+B*a)*realEllipticF φ k + (2*B*(b-a)/k)*(realEllipticF φ k-realEllipticE φ k)) +
    ∑ i ∈ s, C i*(S*((-2/U (ρ i))/(b-a)*realEllipticPi (U (ρ i))⁻¹ φ k))

/-- Unbounded positive interval: `c` and infinity give the reciprocal
sine-squared coordinate. The old polynomial part can introduce a branch
pole at `u=1`, which does not contribute a third-kind head. -/
noncomputable def unboundedCubicPrimitive {ι : Type*} (s : Finset ι) (ρ C : ι → ℝ)
    (a b c x Y A B : ℝ) (t : ℝ) : ℝ :=
  let U (v : ℝ) := (v-c)/(v-b)
  let k := (b-a)/(c-a)
  let S := realLegendreRoot k (U x)/(((c-b)/(x-b)^2)*Y)
  let φ := realAmplitude (U t)
  S*(2*(A+B*b)*realEllipticF φ k +
     (2*B*(c-b)/(1-k))*(realLegendreRoot k (U t)/(1-U t) - realEllipticE φ k +
       (1-k)*realEllipticF φ k)) +
    ∑ i ∈ s, C i*(S*((-2*realEllipticF φ k -
       (2*(1-U (ρ i))/U (ρ i))*realEllipticPi (U (ρ i))⁻¹ φ k)/(ρ i-b)))

private theorem bounded_cubic_primitive {ι : Type*} {s : Finset ι} {ρ C : ι → ℝ}
    {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c) (hx : a < x ∧ x < b)
    (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hp : ∀ i ∈ s, x ≠ ρ i ∧ a ≠ ρ i) :
    HasDerivAt (boundedCubicPrimitive s ρ C a b c x Y A B)
      ((A+B*x+∑ i ∈ s, C i/(x-ρ i))/Y) x := by
  have h := (real_cubic_bounded_affine (A := A) (B := B) hab hbc hx hq hs).fun_add
    (HasDerivAt.fun_sum (u := s) fun i hi =>
      (real_cubic_bounded_pole hab hbc hx hq hs (hp i hi).1 (hp i hi).2).const_mul (C i))
  refine h.congr_deriv ?_
  simp only [div_eq_mul_inv, add_mul, Finset.sum_mul, mul_assoc]

private theorem unbounded_cubic_primitive {ι : Type*} {s : Finset ι} {ρ C : ι → ℝ}
    {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c) (hx : c < x)
    (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hp : ∀ i ∈ s, x ≠ ρ i ∧ b ≠ ρ i ∧ c ≠ ρ i) :
    HasDerivAt (unboundedCubicPrimitive s ρ C a b c x Y A B)
      ((A+B*x+∑ i ∈ s, C i/(x-ρ i))/Y) x := by
  have h := (real_cubic_unbounded_affine (A := A) (B := B) hab hbc hx hq hs).fun_add
    (HasDerivAt.fun_sum (u := s) fun i hi =>
      (real_cubic_unbounded_pole hab hbc hx hq hs (hp i hi).1 (hp i hi).2.1 (hp i hi).2.2).const_mul (C i))
  refine h.congr_deriv ?_
  simp only [div_eq_mul_inv, add_mul, Finset.sum_mul, mul_assoc]

/-- Select the standard bounded or unbounded real amplitude and reflect
for negative leading coefficient. Hold the selection fixed at `x`. -/
noncomputable def realSplitCubicPrimitive {ι : Type*} (s : Finset ι) (ρ C : ι → ℝ)
    (a b c q x Y A B : ℝ) (t : ℝ) : ℝ :=
  if 0 < q then
    if x < b then boundedCubicPrimitive s ρ C a b c x Y A B t
    else unboundedCubicPrimitive s ρ C a b c x Y A B t
  else
    if b < x then -boundedCubicPrimitive s (fun i => -ρ i) (fun i => -C i)
      (-c) (-b) (-a) (-x) Y A (-B) (-t)
    else -unboundedCubicPrimitive s (fun i => -ρ i) (fun i => -C i)
      (-c) (-b) (-a) (-x) Y A (-B) (-t)

private theorem positive_cubic_primitive {ι : Type*} {s : Finset ι} {ρ C : ι → ℝ}
    {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c)
    (hq : 0 < q) (hY : Y ≠ 0) (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hp : ∀ i ∈ s, x ≠ ρ i ∧ a ≠ ρ i ∧ b ≠ ρ i ∧ c ≠ ρ i) :
    HasDerivAt (fun t => if x < b then boundedCubicPrimitive s ρ C a b c x Y A B t
      else unboundedCubicPrimitive s ρ C a b c x Y A B t)
      ((A+B*x+∑ i ∈ s, C i/(x-ρ i))/Y) x := by
  have hv : 0 < (x-a)*(x-b)*(x-c) := pos_of_mul_pos_right (hs ▸ sq_pos_of_ne_zero hY) hq.le
  rcases real_cubic_positive_components hab hbc hv with hx | hx
  · simpa only [ite_eq_left hx.2] using bounded_cubic_primitive (C := C) (A := A) (B := B) hab hbc hx hq hs
      (fun i hi => ⟨(hp i hi).1,(hp i hi).2.1⟩)
  · simpa only [ite_eq_right (not_lt_of_ge (hbc.trans hx).le)] using
      unbounded_cubic_primitive (C := C) (A := A) (B := B) hab hbc hx hq hs
        (fun i hi => ⟨(hp i hi).1,(hp i hi).2.2⟩)

/-- All four real sign components, with a finite set of simple nonbranch
poles and arbitrary sheet choice. -/
theorem real_split_cubic_primitive {ι : Type*} {s : Finset ι} {ρ C : ι → ℝ}
    {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c) (hY : Y ≠ 0)
    (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hp : ∀ i ∈ s, x ≠ ρ i ∧ a ≠ ρ i ∧ b ≠ ρ i ∧ c ≠ ρ i) :
    HasDerivAt (realSplitCubicPrimitive s ρ C a b c q x Y A B)
      ((A+B*x+∑ i ∈ s, C i/(x-ρ i))/Y) x := by
  by_cases hq : 0 < q
  · convert positive_cubic_primitive hab hbc hq hY hs hp (A := A) (B := B) (C := C) using 1
    funext t
    simp only [realSplitCubicPrimitive, ite_eq_left hq]
  · have hq₀ : q ≠ 0 := by
      intro h
      rw [h, zero_mul] at hs
      exact (sq_pos_of_ne_zero hY).ne' hs
    have hq' : 0 < -q := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hq) hq₀)
    have hsq : Y^2 = (-q)*((-x-(-c))*(-x-(-b))*(-x-(-a))) := by
      rw [← real_cubic_reflect, neg_mul_neg, ← hs]
    have hh := positive_cubic_primitive (s := s) (ρ := fun i => -ρ i) (C := fun i => -C i)
      (A := A) (B := -B) (neg_lt_neg hbc) (neg_lt_neg hab) hq' hY hsq
      (fun i hi => by
        have nn {j l : ℝ} (h : j ≠ l) : -j ≠ -l := fun he => h (by simpa using congrArg Neg.neg he)
        exact ⟨nn (hp i hi).1, nn (hp i hi).2.2.2, nn (hp i hi).2.2.1, nn (hp i hi).2.1⟩)
    have hd := (hh.comp x (hasDerivAt_id x).neg).neg
    refine (hd.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, id_eq, neg_lt_neg_iff, realSplitCubicPrimitive, ite_eq_right hq]
      split <;> rfl
    · simp only [neg_mul_neg, mul_neg_one, neg_neg, neg_sub_neg, neg_div, id_eq]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← neg_sub x (ρ i), div_neg, neg_neg]

private theorem positive_cubic_same_anchor_scale {ι : Type*} (s : Finset ι) (ρ C : ι → ℝ)
    {a b c q x y Yx Yy : ℝ} (A B : ℝ) (hab : a < b) (hbc : b < c) (hq : 0 < q)
    (hx : Yx ≠ 0) (hy : Yy ≠ 0)
    (hsx : Yx^2 = q*((x-a)*(x-b)*(x-c))) (hsy : Yy^2 = q*((y-a)*(y-b)*(y-c)))
    (hside : x < b ↔ y < b) (hsign : 0 < Yx ↔ 0 < Yy) :
    (if x < b then boundedCubicPrimitive s ρ C a b c x Yx A B
      else unboundedCubicPrimitive s ρ C a b c x Yx A B) =
    (if y < b then boundedCubicPrimitive s ρ C a b c y Yy A B
      else unboundedCubicPrimitive s ρ C a b c y Yy A B) := by
  have hc := sub_pos.mpr (hab.trans hbc)
  have hQ := mul_pos hq hc
  have comp {t Z : ℝ} (hz : Z ≠ 0) (hs : Z^2 = q*((t-a)*(t-b)*(t-c))) :=
    real_cubic_positive_components hab hbc (pos_of_mul_pos_right (hs ▸ sq_pos_of_ne_zero hz) hq.le)
  have scale {t Z u d : ℝ} (hz : Z ≠ 0) (hs : Z^2 = q*((t-a)*(t-b)*(t-c)))
      (hd : 0 < d) (hu : 0 < u) (hu₁ : u < 1) (hk : (b-a)/(c-a) < 1)
      (he : d^2*((t-a)*(t-b)*(t-c)) = (c-a)*u*(1-u)*(1-((b-a)/(c-a))*u)) :
      realLegendreRoot ((b-a)/(c-a)) u/(d*Z) = (if 0 < Z then 1 else -1)/Real.sqrt (q*(c-a)) := by
    have hk' : 0 < 1-((b-a)/(c-a))*u := by
      have := mul_lt_mul_of_pos_right hk hu
      linarith
    have he' : d^2 * Z^2 = (q*(c-a))*u*(1-u)*(1-((b-a)/(c-a))*u) := by
      rw [hs]
      linear_combination q*he
    simpa only [mul_pos_iff_of_pos_left hd] using
      real_chart_scale_eq hu hu₁ hk' hQ (mul_ne_zero hd.ne' hz) he'
  by_cases hxb : x < b
  · have hyb := hside.mp hxb
    have hx' := (comp hx hsx).resolve_right (not_lt_of_ge (hxb.trans hbc).le)
    have hy' := (comp hy hsy).resolve_right (not_lt_of_ge (hyb.trans hbc).le)
    obtain ⟨hu,hu₁,hk,he⟩ := real_cubic_chart_bounded hab hbc hx'
    obtain ⟨hv,hv₁,_,he'⟩ := real_cubic_chart_bounded hab hbc hy'
    have hd := inv_pos.mpr (sub_pos.mpr hab)
    rw [ite_eq_left hxb, ite_eq_left hyb]
    funext t
    dsimp only [boundedCubicPrimitive]
    simp only [scale hx hsx hd hu hu₁ hk he, scale hy hsy hd hv hv₁ hk he', hsign]
  · have hyb := mt hside.mpr hxb
    have hx' := (comp hx hsx).resolve_left (fun h => hxb h.2)
    have hy' := (comp hy hsy).resolve_left (fun h => hyb h.2)
    obtain ⟨hu,hu₁,hk,_,he⟩ := real_cubic_chart_unbounded hab hbc hx'
    obtain ⟨hv,hv₁,_,_,he'⟩ := real_cubic_chart_unbounded hab hbc hy'
    have hdx := div_pos (sub_pos.mpr hbc) (sq_pos_of_pos (sub_pos.mpr (hbc.trans hx')))
    have hdy := div_pos (sub_pos.mpr hbc) (sq_pos_of_pos (sub_pos.mpr (hbc.trans hy')))
    rw [ite_eq_right hxb, ite_eq_right hyb]
    funext t
    dsimp only [unboundedCubicPrimitive]
    simp only [scale hx hsx hdx hu hu₁ hk he, scale hy hsy hdy hv hv₁ hk he', hsign]

/-- Moving the evaluation point within the same real component and on the
same sheet does not change the selected primitive. This permits a fixed
anchor on a punctured interval ending at a branch point. -/
theorem real_split_cubic_same_anchor_scale {ι : Type*} (s : Finset ι) (ρ C : ι → ℝ)
    {a b c q x y Yx Yy : ℝ} (A B : ℝ) (hab : a < b) (hbc : b < c)
    (hx : Yx ≠ 0) (hy : Yy ≠ 0)
    (hsx : Yx^2 = q*((x-a)*(x-b)*(x-c))) (hsy : Yy^2 = q*((y-a)*(y-b)*(y-c)))
    (hside : (x < b ↔ y < b) ∧ (b < x ↔ b < y)) (hsign : 0 < Yx ↔ 0 < Yy) :
    realSplitCubicPrimitive s ρ C a b c q x Yx A B =
      realSplitCubicPrimitive s ρ C a b c q y Yy A B := by
  by_cases hq : 0 < q
  · funext t
    simp only [realSplitCubicPrimitive, ite_eq_left hq]
    simpa only [ite_apply] using congrFun (positive_cubic_same_anchor_scale s ρ C A B hab hbc hq hx hy hsx hsy hside.1 hsign) t
  · have hq₀ := left_ne_zero_of_mul (hsx ▸ (sq_pos_of_ne_zero hx).ne')
    have hq' : 0 < -q := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hq) hq₀)
    have he {v Z : ℝ} (hs : Z^2 = q*((v-a)*(v-b)*(v-c))) :
        Z^2 = (-q)*((-v-(-c))*(-v-(-b))*(-v-(-a))) := by
      rw [← real_cubic_reflect, neg_mul_neg, ← hs]
    have h := positive_cubic_same_anchor_scale s (fun i => -ρ i) (fun i => -C i) A (-B)
      (neg_lt_neg hbc) (neg_lt_neg hab) hq' hx hy (he hsx) (he hsy)
      (by simpa only [neg_lt_neg_iff] using hside.2) hsign
    funext t
    have ht := congrFun h (-t)
    simp only [realSplitCubicPrimitive, ite_eq_right hq]
    simp only [neg_lt_neg_iff] at ht
    split_ifs at ht ⊢ <;> exact congrArg Neg.neg ht

open Polynomial in
/-- B2 followed by the sign-specific real B3 terminal. Only real linear
factors occur in the rational coefficient of the normalized split family.
A branch factor is removed completely before applying the chart. -/
theorem real_split_cubic_hermite_primitive_uniform {ι : Type*} {s : Finset ι} {ρ : ι → ℝ}
    {a b c q : ℝ} (hab : a < b) (hbc : b < c) (hq : q ≠ 0)
    (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ),
      ∀ {Y : ℝ → ℝ} {x : ℝ}, Y x ≠ 0 → Y x ^ 2 = q*((x-a)*(x-b)*(x-c)) →
        HasDerivAt Y (q*((x-b)*(x-c)+(x-a)*(x-c)+(x-a)*(x-b))/(2*Y x)) x →
        (∀ i ∈ s, x ≠ ρ i) → RationalGerm x D ∧
      let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
      HasDerivAt (fun t => D t * Y t + realSplitCubicPrimitive poles ρ C a b c q x (Y x) A B t)
        ((N.eval x / ∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  let q₀ := -q*a*b*c
  let q₁ := q*(a*b+a*c+b*c)
  let q₂ := -q*(a+b+c)
  let P : Polynomial ℝ := Polynomial.C q * ((X-Polynomial.C a)*(X-Polynomial.C b)*(X-Polynomial.C c))
  have hP : Polynomial.C q₀+Polynomial.C q₁*X+Polynomial.C q₂*X^2+Polynomial.C q*X^3 = P := by
    dsimp [q₀,q₁,q₂,P]
    simp only [map_neg, map_add, map_mul]
    ring
  have sqP : Squarefree P := by
    have h (u v : ℝ) (hne : u ≠ v) : IsCoprime (X-C u) (X-C v) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    have ha := h a b hab.ne
    have hac := h a c (hab.trans hbc).ne
    have hbc' := h b c hbc.ne
    have hu : IsUnit (Polynomial.C q) := hq.isUnit.map Polynomial.C
    dsimp [P]
    exact squarefree_mul_iff.mpr ⟨hu.isRelPrime_left, hu.squarefree,
      squarefree_mul_iff.mpr ⟨(hac.mul_left hbc').isRelPrime, squarefree_mul_iff.mpr
        ⟨ha.isRelPrime, (prime_X_sub_C a).squarefree, (prime_X_sub_C b).squarefree⟩,
        (prime_X_sub_C c).squarefree⟩⟩
  let G (i : ι) : Polynomial ℝ := X-Polynomial.C (ρ i)
  have hg (x : ℝ) (i : ι) : (G i).eval x = x-ρ i := by simp [G]
  have hcop : Set.Pairwise ↑s (fun i j => IsCoprime (G i) (G j)) := fun i hi j hj hij =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hρ hi hj hij)).isUnit
  have hfac (i : ι) : G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i) := by
    exact (dvd_or_isCoprime (G i) P (irreducible_X_sub_C (ρ i))).imp_right
      (fun h => ⟨(prime_X_sub_C (ρ i)).squarefree, h.symm⟩)
  obtain ⟨D,A,B,R,hR,h⟩ := hermite_reduce_cubic_rational_uniform (G := G) (s := s) hq
    (fun i _ => monic_X_sub_C (ρ i)) hcop n N (hP ▸ sqP) (fun i _ => hP ▸ hfac i)
  let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
  let W (i : ι) := ∑ j : Fin (n i), (R i j).coeff 0
  have hres (x : ℝ) (i : ι) (hi : i ∈ s) (j : Fin (n i)) : (R i j).eval x = (R i j).coeff 0 := by
    by_cases hzero : R i j = 0
    · simp [hzero]
    have hd : (R i j).degree < 1 := by simpa [G] using (hR i hi j).1
    have hn : (R i j).natDegree < 1 := (natDegree_lt_iff_degree_lt hzero).mpr (by simpa using hd)
    exact (congrArg (Polynomial.eval x) (eq_C_of_natDegree_le_zero (by omega : (R i j).natDegree ≤ 0))).trans eval_C
  have hWs (i : ι) (hi : i ∈ s) (hin : i ∉ poles) : W i = 0 := by
    have hNot : ¬(ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c) := fun h => hin (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hRoot : ρ i = a ∨ ρ i = b ∨ ρ i = c := by simpa only [not_and_or, not_not] using hNot
    have hdvd : G i ∣ P := by
      change X-Polynomial.C (ρ i) ∣ P
      rw [dvd_iff_isRoot, IsRoot.def]
      rcases hRoot with h | h | h <;> simp [P,h]
    exact Finset.sum_eq_zero fun j _ => by rw [(hR i hi j).2 (hP ▸ hdvd), coeff_zero]
  refine ⟨D,A,B,W,?_⟩
  intro Y x hY hs hy hx
  have hS : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q*x^3 := by
    rw [hs]
    dsimp [q₀,q₁,q₂]
    ring
  have hD : HasDerivAt Y ((q₁+2*q₂*x+3*q*x^2)/(2*Y x)) x := by
    refine hy.congr_deriv ?_
    congr 1
    dsimp [q₁,q₂]
    ring
  obtain ⟨hDg,hH⟩ := h (fun i hi => hg x i ▸ sub_ne_zero.mpr (hx i hi))
  specialize hH hY hS hD
  have he : (∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x) =
      ∑ i ∈ poles, W i/(x-ρ i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [hres x i hi,hg,← Finset.sum_div]
    by_cases hin : ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
    · rw [ite_eq_left hin]
    · change W i/(x-ρ i) = _
      rw [ite_eq_right hin, hWs i hi (by simp [poles,hin]), zero_div]
  have hp (i : ι) (hi : i ∈ poles) : x ≠ ρ i ∧ a ≠ ρ i ∧ b ≠ ρ i ∧ c ≠ ρ i := by
    obtain ⟨his,ha,hb,hc⟩ := Finset.mem_filter.mp hi
    exact ⟨hx i his, Ne.symm ha, Ne.symm hb, Ne.symm hc⟩
  rw [he] at hH
  simp_rw [hg] at hH
  refine ⟨hDg,?_⟩
  refine (hH.fun_add (real_split_cubic_primitive hab hbc hY hs hp)).congr_deriv ?_
  rw [← add_div, sub_add_cancel]

/-- Choose one real chart at the anchor and one Hermite reduction for the
whole component. The derivative theorem still excludes active poles at the
evaluation point. -/
theorem real_split_cubic_hermite_fixed_anchor {ι : Type*} {s : Finset ι} {ρ : ι → ℝ}
    {a b c q z Z : ℝ} (hab : a < b) (hbc : b < c) (hZ : Z ≠ 0)
    (hSz : Z^2 = q*((z-a)*(z-b)*(z-c))) (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ),
      ∀ {Y : ℝ → ℝ} {x : ℝ}, Y x ≠ 0 → Y x ^ 2 = q*((x-a)*(x-b)*(x-c)) →
        HasDerivAt Y (q*((x-b)*(x-c)+(x-a)*(x-c)+(x-a)*(x-b))/(2*Y x)) x →
        (∀ i ∈ s, x ≠ ρ i) → ((x < b ↔ z < b) ∧ (b < x ↔ b < z)) → (0 < Y x ↔ 0 < Z) →
        RationalGerm x D ∧
        let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
        HasDerivAt (fun t => D t * Y t + realSplitCubicPrimitive poles ρ C a b c q z Z A B t)
          ((N.eval x / ∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  have hq := left_ne_zero_of_mul (hSz ▸ (sq_pos_of_ne_zero hZ).ne')
  obtain ⟨D,A,B,C,h⟩ := real_split_cubic_hermite_primitive_uniform hab hbc hq hρ n N
  refine ⟨D,A,B,C,?_⟩
  intro Y x hY hs hy hx hside hsign
  let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
  obtain ⟨hD,hF⟩ := h hY hs hy hx
  have he := real_split_cubic_same_anchor_scale poles ρ C A B hab hbc hY hZ hs hSz hside hsign
  exact ⟨hD, by dsimp only at hF ⊢; rw [he] at hF; exact hF⟩

open Polynomial in
/-- On a regular point of the real split cubic, specialize the fixed reduction. -/
theorem real_split_cubic_hermite_primitive {ι : Type*} {s : Finset ι} {ρ : ι → ℝ}
    {a b c q x : ℝ} {Y : ℝ → ℝ} (hab : a < b) (hbc : b < c) (hY : Y x ≠ 0)
    (hs : Y x ^ 2 = q*((x-a)*(x-b)*(x-c)))
    (hy : HasDerivAt Y (q*((x-b)*(x-c)+(x-a)*(x-c)+(x-a)*(x-b))/(2*Y x)) x)
    (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ s, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ), RationalGerm x D ∧
      let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
      HasDerivAt (fun t => D t * Y t + realSplitCubicPrimitive poles ρ C a b c q x (Y x) A B t)
        ((N.eval x / ∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  have hq : q ≠ 0 := by
    intro h
    rw [h,zero_mul] at hs
    exact (sq_pos_of_ne_zero hY).ne' hs
  obtain ⟨D,A,B,C,h⟩ := real_split_cubic_hermite_primitive_uniform hab hbc hq hρ n N
  exact ⟨D,A,B,C,h hY hs hy hx⟩

end OSR.RubiExtension.Toolkit
