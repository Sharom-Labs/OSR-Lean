module

public import OSR.RubiExtension.Toolkit.LowDegreeIntegral
public import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rational and conic cases in the original variable

Use the supplied roots of the original quadratic factors, not the
principal root of their product. A constant fractional factor does
not raise the curve degree. The original variable avoids a spurious
ramification at zero in these cases.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Polynomial OSR.FractionalPower
open scoped Topology BigOperators

variable {K : Type} [RCLike K]

/-- Polynomial contributing to the radicand of an integral or half-integral
quadratic order in the original variable. -/
noncomputable def QuadraticOrder.evenRadicand (n : QuadraticOrder) (a b : K) : Polynomial K :=
  match n with
  | .integral _ => 1
  | .half _ => C b * X^2 + C a

/-- The integer order of the rational coefficient after taking the original
reciprocal square root out of a half-order factor. -/
def QuadraticOrder.rationalOrder (n : QuadraticOrder) : ℤ :=
  match n with
  | .integral j => j
  | .half j => j+1

/-- Only nonconstant fractional factors contribute to the curve's degree. -/
theorem quadratic_order_evenRadicand_degree_le (n : QuadraticOrder) (a b : K) :
    (n.evenRadicand a b).natDegree ≤ (if b = 0 then 0 else match n with
      | .integral _ => 0 | .half _ => 2) := by
  classical
  cases n <;> by_cases hb : b = 0 <;> simp [QuadraticOrder.evenRadicand,hb]

/-- Whether an order contributes its own square root. -/
def QuadraticOrder.isHalf : QuadraticOrder → Bool
  | .integral _ => false
  | .half _ => true

/-- A vanishing slope cannot count as an active quadratic radical. This
bound is sufficient to dispatch the original-variable conic case without
factoring anything when at most one fractional base is nonconstant. -/
theorem even_binomial_radical_degree_le {ι : Type*} [DecidableEq K]
    (S : Finset ι) (a b : ι → K) (e : ι → QuadraticOrder) :
    let active (i : ι) := decide (b i ≠ 0) && (e i).isHalf
    let Q := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
    Q.natDegree ≤ 2*(S.filter fun i => active i = true).card := by
  intro active Q
  have hd (i : ι) : ((e i).evenRadicand (a i) (b i)).natDegree ≤ if active i = true then 2 else 0 := by
    have h := quadratic_order_evenRadicand_degree_le (e i) (a i) (b i)
    cases he : e i <;> by_cases hb : b i = 0 <;>
      simpa [active,he,hb,QuadraticOrder.isHalf] using h
  calc
    _ ≤ ∑ i ∈ S, ((e i).evenRadicand (a i) (b i)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i ∈ S, if active i = true then (2 : ℕ) else 0 := Finset.sum_le_sum fun i _ => hd i
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

private theorem rationalGerm_even_affine (a b x : K) : RationalGerm x (fun t => a+b*t^2) :=
  (RationalGerm.constant a).add ((RationalGerm.pow 2).const_mul b)

private theorem rationalGerm_prod {ι : Type*} {x : K} (S : Finset ι) (F : ι → K → K)
    (h : ∀ i ∈ S, RationalGerm x (F i)) : RationalGerm x (fun t => ∏ i ∈ S, F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using RationalGerm.constant (x := x) (1 : K)
  | insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem normalized_even_product {ι : Type*} {x : K}
    (S : Finset ι) (a b : ι → K) (e : ι → QuadraticOrder) (m : ℤ)
    (Y : ι → K → K) (f : ι → K)
    (hm : m < 0 → x ≠ 0) (hden : ∀ i ∈ S, (e i).rationalOrder < 0 → a i+b i*x^2 ≠ 0)
    (hy : ∀ i ∈ S, Y i x ≠ 0 ∧ DifferentiableAt K (Y i) x ∧
      (fun t => (Y i t)^2) =ᶠ[𝓝 x] ((e i).evenRadicand (a i) (b i)).eval)
    (he : ∀ i ∈ S, f i = (a i+b i*x^2)^(e i).rationalOrder/Y i x) :
    let Q := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
    let Z (t : K) := ∏ i ∈ S, Y i t
    Z x ≠ 0 ∧ DifferentiableAt K Z x ∧ (fun t => Z t^2) =ᶠ[𝓝 x] Q.eval ∧
      ∃ N D : Polynomial K, D.eval x ≠ 0 ∧ N.eval x/D.eval x/Z x = x^m*(∏ i ∈ S, f i) := by
  intro Q Z
  classical
  have hd : DifferentiableAt K Z x := by
    change DifferentiableAt K (fun t => ∏ i ∈ S, Y i t) x
    clear he hden
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simpa only [Finset.prod_insert hi] using (hy i (Finset.mem_insert_self _ _)).2.1.fun_mul
        (ih fun j hj => hy j (Finset.mem_insert_of_mem hj))
  have hs : (fun t => Z t^2) =ᶠ[𝓝 x] Q.eval := by
    have hh : ∀ᶠ t in 𝓝 x, ∀ i ∈ S, (Y i t)^2 = ((e i).evenRadicand (a i) (b i)).eval t :=
      (Finset.eventually_all S).mpr fun i hi => (hy i hi).2.2
    filter_upwards [hh] with t ht
    simp only [Z,Q,eval_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl ht
  have hR := rationalGerm_prod S (fun i t => (a i+b i*t^2)^(e i).rationalOrder)
    (fun i hi => (rationalGerm_even_affine (a i) (b i) x).zpow _ (hden i hi))
  have hX : RationalGerm x (fun t : K => t) := by simpa using RationalGerm.pow (x := x) 1
  obtain ⟨N,D,hD,hr⟩ := (hX.zpow m hm).mul hR
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i hi => (hy i hi).1,hd,hs,N,D,hD,?_⟩
  rw [← hr.self_of_nhds, mul_div_assoc]
  congr 1
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => (he i hi).symm

private theorem low_even_product {ι : Type*} {x : K}
    (S : Finset ι) (a b : ι → K) (e : ι → QuadraticOrder) (m : ℤ)
    (Y : ι → K → K) (f : ι → K)
    (hm : m < 0 → x ≠ 0) (hden : ∀ i ∈ S, (e i).rationalOrder < 0 → a i+b i*x^2 ≠ 0)
    (hy : ∀ i ∈ S, Y i x ≠ 0 ∧ DifferentiableAt K (Y i) x ∧
      (fun t => (Y i t)^2) =ᶠ[𝓝 x] ((e i).evenRadicand (a i) (b i)).eval)
    (he : ∀ i ∈ S, f i = (a i+b i*x^2)^(e i).rationalOrder/Y i x)
    (hlow : let Q := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
      Q.natDegree ≤ 2 ∨ (Q.natDegree ≤ 4 ∧ ¬Squarefree Q))
    (terminal : ∀ {Z : K → K} {P M Q : Polynomial K}, P = M^2*Q → Squarefree Q → Q.natDegree ≤ 2 →
      Z x ≠ 0 → DifferentiableAt K Z x → ((fun t => Z t^2) =ᶠ[𝓝 x] P.eval) →
      ∀ N D : Polynomial K, D.eval x ≠ 0 → ∃ F : K → K, HasDerivAt F (N.eval x/D.eval x/Z x) x) :
    ∃ F : K → K, HasDerivAt F (x^m*(∏ i ∈ S, f i)) x := by
  let P := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
  let Z (t : K) := ∏ i ∈ S, Y i t
  obtain ⟨hZ,hd,hs,N,D,hD,hND⟩ := normalized_even_product S a b e m Y f hm hden hy he
  change (fun t => Z t^2) =ᶠ[𝓝 x] P.eval at hs
  have hP : P ≠ 0 := fun hz => (pow_ne_zero 2 hZ) (by simpa [Z,hz] using hs.self_of_nhds)
  have hQ : ∃ M Q : Polynomial K, Squarefree Q ∧ P = M^2*Q ∧ Q.natDegree ≤ 2 := by
    rcases hlow with hdeg | ⟨hdeg,hrep⟩
    · change P.natDegree ≤ 2 at hdeg
      obtain ⟨M,Q,hM,hQ,he⟩ := polynomial_squarefree_decomposition hP
      have hdQ : P.natDegree = 2*M.natDegree+Q.natDegree := by
        rw [he,natDegree_mul (pow_ne_zero _ hM.ne_zero) hQ.ne_zero,natDegree_pow]
      exact ⟨M,Q,hQ,he,by omega⟩
    · obtain ⟨M,Q,_,hQ,he,hd⟩ := polynomial_collision_low_degree hP hdeg hrep
      exact ⟨M,Q,hQ,he,hd⟩
  obtain ⟨M,Q,hQ,he,hq⟩ := hQ
  obtain ⟨F,hF⟩ := terminal he hQ hq hZ hd hs N D hD
  exact ⟨F,hF.congr_deriv hND⟩

/-- Real B1/B4 directly on the original binomials, including regular zero
and constant half-orders. Two nonconstant half-orders are also allowed
when their radicands have a repeated factor. -/
theorem real_low_degree_even_binomial_product {ι : Type*} {x : ℝ}
    (S : Finset ι) (a b : ι → ℝ) (e : ι → QuadraticOrder) (m : ℤ)
    (hm : m < 0 → x ≠ 0)
    (h : ∀ i ∈ S, match e i with
      | .integral j => j < 0 → a i+b i*x^2 ≠ 0
      | .half _ => 0 < a i+b i*x^2)
    (hlow : let Q := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
      Q.natDegree ≤ 2 ∨ (Q.natDegree ≤ 4 ∧ ¬Squarefree Q)) :
    ∃ F : ℝ → ℝ, HasDerivAt F (x^m * ∏ i ∈ S, (a i+b i*x^2)^((e i).value : ℝ)) x := by
  let U (i : ι) (t : ℝ) := a i+b i*t^2
  let Y (i : ι) (t : ℝ) := match e i with
    | .integral _ => 1
    | .half _ => Real.sqrt (U i t)
  let f (i : ι) := (U i x)^((e i).value : ℝ)
  have hden (i : ι) (hi : i ∈ S) : (e i).rationalOrder < 0 → U i x ≠ 0 := by
    have h' := h i hi
    cases he : e i with
    | integral j => rw [he] at h'; exact h'
    | half j => rw [he] at h'; exact fun _ => h'.ne'
  have hy (i : ι) (hi : i ∈ S) : Y i x ≠ 0 ∧ DifferentiableAt ℝ (Y i) x ∧
      (fun t => (Y i t)^2) =ᶠ[𝓝 x] ((e i).evenRadicand (a i) (b i)).eval := by
    have h' := h i hi
    cases he : e i with
    | integral j => simp [Y,he,QuadraticOrder.evenRadicand]
    | half j =>
      rw [he] at h'
      have hd : DifferentiableAt ℝ (U i) x := by dsimp [U]; fun_prop
      change 0 < U i x at h'
      simp only [Y, he, QuadraticOrder.evenRadicand]
      refine ⟨(Real.sqrt_pos.mpr h').ne', (Real.hasDerivAt_sqrt h'.ne').differentiableAt.comp x hd, ?_⟩
      filter_upwards [continuousAt_const.eventually_lt hd.continuousAt h'] with t ht
      simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,U,add_comm] using Real.sq_sqrt ht.le
  have he (i : ι) (hi : i ∈ S) : f i = (U i x)^(e i).rationalOrder/Y i x := by
    have h' := h i hi
    cases hh : e i with
    | integral j => simp [f,hh,QuadraticOrder.value,QuadraticOrder.rationalOrder,Y,Real.rpow_intCast]
    | half j =>
      rw [hh] at h'
      simp only [f,Y,hh,QuadraticOrder.value,QuadraticOrder.rationalOrder]
      simpa only [one_div] using real_half_order h' j
  exact low_even_product S a b e m Y f hm hden hy he hlow real_low_degree_integral

/-- Complex B1/B4 in the original variable. A half-order is taken on the
principal domain of its own base, while integral orders have no slit test. -/
theorem complex_low_degree_even_binomial_product {ι : Type*} {x : ℂ}
    (S : Finset ι) (a b : ι → ℂ) (e : ι → QuadraticOrder) (m : ℤ)
    (hm : m < 0 → x ≠ 0)
    (h : ∀ i ∈ S, match e i with
      | .integral j => j < 0 → a i+b i*x^2 ≠ 0
      | .half _ => a i+b i*x^2 ∈ Complex.slitPlane)
    (hlow : let Q := ∏ i ∈ S, (e i).evenRadicand (a i) (b i)
      Q.natDegree ≤ 2 ∨ (Q.natDegree ≤ 4 ∧ ¬Squarefree Q)) :
    ∃ F : ℂ → ℂ, HasDerivAt F (x^m * ∏ i ∈ S, (a i+b i*x^2)^((e i).value : ℂ)) x := by
  let U (i : ι) (t : ℂ) := a i+b i*t^2
  let Y (i : ι) (t : ℂ) := match e i with
    | .integral _ => 1
    | .half _ => ComplexFunctions.sqrt (U i t)
  let f (i : ι) := (U i x)^((e i).value : ℂ)
  have hden (i : ι) (hi : i ∈ S) : (e i).rationalOrder < 0 → U i x ≠ 0 := by
    have h' := h i hi
    cases he : e i with
    | integral j => rw [he] at h'; exact h'
    | half j => rw [he] at h'; exact fun _ => Complex.slitPlane_ne_zero h'
  have hy (i : ι) (hi : i ∈ S) : Y i x ≠ 0 ∧ DifferentiableAt ℂ (Y i) x ∧
      (fun t => (Y i t)^2) =ᶠ[𝓝 x] ((e i).evenRadicand (a i) (b i)).eval := by
    have h' := h i hi
    cases he : e i with
    | integral j => simp [Y,he,QuadraticOrder.evenRadicand]
    | half j =>
      rw [he] at h'
      have hd : HasStrictDerivAt (U i) (b i*(2*x)) x := by
        have h := (((hasStrictDerivAt_id x).fun_pow 2).const_mul (b i)).const_add (a i)
        simpa [U, id_eq] using h
      simp only [Y,he,QuadraticOrder.evenRadicand]
      refine ⟨OSR.SymbolicDerivative.FnC.sqrt_ne_zero h',
        (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hd h').hasDerivAt.differentiableAt, ?_⟩
      exact .of_forall fun t => by
        simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,U,add_comm] using
          OSR.SymbolicDerivative.FnC.sqrt_sq (U i t)
  have he (i : ι) (hi : i ∈ S) : f i = (U i x)^(e i).rationalOrder/Y i x := by
    have h' := h i hi
    cases hh : e i with
    | integral j => simp [f,hh,QuadraticOrder.value,QuadraticOrder.rationalOrder,Y,Complex.cpow_intCast]
    | half j =>
      rw [hh] at h'
      let u := U i x
      have hu : u ≠ 0 := Complex.slitPlane_ne_zero h'
      have hn : ComplexFunctions.sqrt u ≠ 0 := OSR.SymbolicDerivative.FnC.sqrt_ne_zero h'
      change (U i x)^((e i).value : ℂ) = _
      simp only [hh,QuadraticOrder.value,QuadraticOrder.rationalOrder,Y]
      change u^(2⁻¹+(j : ℂ)) = u^(j+1)/ComplexFunctions.sqrt u
      rw [Complex.cpow_add _ _ hu, Complex.cpow_intCast, zpow_add_one₀ hu, ← ComplexFunctions.sqrt]
      apply (eq_div_iff hn).2
      calc
        _ = u^j*(ComplexFunctions.sqrt u)^2 := by ring
        _ = _ := by rw [OSR.SymbolicDerivative.FnC.sqrt_sq]
  exact low_even_product S a b e m Y f hm hden hy he hlow complex_low_degree_integral

end OSR.RubiExtension.Toolkit
