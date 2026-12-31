module

public import OSR.RubiExtension.Toolkit.ComplexLegendreEndpoint
public import OSR.RubiExtension.Toolkit.ComplexSplitCubicIntegral
import OSR.RubiExtension.Toolkit.CollectedCubicIntegral
import OSR.RubiExtension.Toolkit.ComplexCubicChartSelection
import OSR.RubiExtension.Toolkit.ComplexSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.Hypergeometric3F2Calc

@[expose] public section

/-! # Complex three-binomial pullbacks on fixed charts

For even weight the reciprocal coordinate moves the zero branch to
infinity; a pole can survive at the old infinity. For odd weight the
cubic is already affine and the monomial may contribute a pole at zero.
In both cases the given order of the binomial roots fixes the chart.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial OSR.FractionalPower
open scoped BigOperators Classical

theorem complex_binomial_half_order {z : ℂ} (hz : z ≠ 0) (p : ℤ) :
    z^((1/2 : ℂ)+(p : ℂ)) = z^(p+1)/ComplexFunctions.sqrt z := by
  have hs := OSR.SymbolicDerivative.FnC.sqrt_sq z
  have hS : ComplexFunctions.sqrt z ≠ 0 := fun h => hz (by simpa [h] using hs.symm)
  rw [Complex.cpow_add _ _ hz, Complex.cpow_intCast, zpow_add_one₀ hz]
  -- Only the first factor is a principal square root; the integer shift has no cut.
  rw [one_div, ← ComplexFunctions.sqrt]
  change ComplexFunctions.sqrt z * z^p = z^p*z/ComplexFunctions.sqrt z
  apply (eq_div_iff hS).2
  calc
    _ = z^p*(ComplexFunctions.sqrt z)^2 := by ring
    _ = _ := by rw [hs]

/-- Original-variable complex B1–B3 with even integer monomial weight and
three half-orders. The source radicals must be regular and the displayed
fixed chart must be admissible. The order of `a,b` is not a sorting claim. -/
theorem complex_three_binomial_even_primitive {x : ℂ} (hx : x ≠ 0)
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective (Fin.cases (0 : ℂ) fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let A := (ρ 0)⁻¹
    let B := (ρ 1)⁻¹
    let C := (ρ 2)⁻¹
    let U := cubicLegendreCoordinate A B
    let v := U (x^2)⁻¹
    let k := (B-A)/(C-A)
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2) *
      ∏ i, ComplexFunctions.sqrt (a i+b i*t)
    let Z (v : ℂ) := v^2*Y v⁻¹
    let q := (∏ i, b i)*(-ρ 0)*(-ρ 1)*(-ρ 2)
    1-v ∈ Complex.slitPlane → 1-k*v ∈ Complex.slitPlane →
    ρ 0/x^2 ∈ Complex.slitPlane →
    ∃ (D : ℂ → ℂ) (c₀ c₁ : ℂ) (R : Option (Fin 4) → ℂ), RationalGerm v D ∧
      let ρ₄ (i : Fin 4) : ℂ := Fin.cases 0 ρ i
      let T := (Finset.univ.filter fun i : Fin 4 => ρ₄ i ≠ 0).insertNone
      let τ (i : Option (Fin 4)) := i.elim 0 fun j => (ρ₄ j)⁻¹
      HasDerivAt (fun t => -(2 : ℂ)⁻¹*
        complexSplitCubicPrimitive T τ R A B C q (x^2)⁻¹ Z D c₀ c₁ (t^2)⁻¹)
        (x^(2*j)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  classical
  intro ρ A B C U v k Y Z q hv1 hvk hp
  let f (i : Fin 3) (t : ℂ) := a i+b i*t
  let y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (f i t)
  let ρ₄ (i : Fin 4) : ℂ := Fin.cases 0 ρ i
  have hn (i : Fin 3) : ρ i ≠ 0 := fun h => Fin.succ_ne_zero i (hρ (show ρ₄ i.succ = ρ₄ 0 from h))
  have hi : Function.Injective ρ := fun i j h => Fin.succ_inj.mp (hρ (show ρ₄ i.succ = ρ₄ j.succ from h))
  have hfac (i : Fin 3) (t : ℂ) : f i t = b i*(t-ρ i) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hf₀ (i : Fin 3) : f i (x^2) ≠ 0 := Complex.slitPlane_ne_zero (hsl i)
  have hx₂ : x^2 ≠ 0 := pow_ne_zero _ hx
  have hS (t : ℂ) : ComplexFunctions.sqrt t^2 = t := OSR.SymbolicDerivative.FnC.sqrt_sq t
  have hsqrt (t : ℂ) (ht : t ≠ 0) : ComplexFunctions.sqrt t ≠ 0 :=
    fun h => ht (by simpa [h] using (hS t).symm)
  have hy : y (x^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hsqrt _ (hf₀ i)
  have hY : Y (x^2) = x*y (x^2) := by
    change x*ComplexFunctions.sqrt (x^2/x^2)*y (x^2) = _
    rw [div_self hx₂, OSR.Toolkit.complex_sqrt_one, mul_one]
  have hY₀ : Y (x^2) ≠ 0 := by rw [hY]; exact mul_ne_zero hx hy
  have hdY : DifferentiableAt ℂ Y (x^2) := by
    have hdR (i : Fin 3) : DifferentiableAt ℂ (fun t => ComplexFunctions.sqrt (f i t)) (x^2) := by
      have hlin : HasStrictDerivAt (f i) (b i) (x^2) := by
        simpa [f, add_comm] using ((hasStrictDerivAt_id (x^2)).const_mul (b i)).add_const (a i)
      exact (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hlin (hsl i)).hasDerivAt.differentiableAt
    -- The normalized sheet is local at x², including when x² is on a root cut.
    have hlin : HasStrictDerivAt (fun t : ℂ => t/x^2) (x^2)⁻¹ (x^2) := by
      simpa [div_eq_mul_inv,mul_comm] using (hasStrictDerivAt_id (x^2)).const_mul (x^2)⁻¹
    have hsl₁ : x^2/x^2 ∈ Complex.slitPlane := by
      rw [div_self hx₂]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hdS := (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hlin hsl₁).hasDerivAt.differentiableAt.const_mul x
    have hf : Y = fun t => x*ComplexFunctions.sqrt (t/x^2)*
        (ComplexFunctions.sqrt (f 0 t)*(ComplexFunctions.sqrt (f 1 t)*ComplexFunctions.sqrt (f 2 t))) := by
      funext t
      dsimp only [Y,f]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
      rfl
    rw [hf]
    exact hdS.mul ((hdR 0).mul ((hdR 1).mul (hdR 2)))
  let q₀ := ∏ i, b i
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => q₀*((t-0)*(t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
    apply Filter.Eventually.of_forall
    intro t
    have hc : x^2*(t/x^2) = t := by field_simp [hx₂]
    change (x*ComplexFunctions.sqrt (t/x^2)*y t)^2 = _
    simp only [mul_pow,hS,hc,y,← Finset.prod_pow]
    simp only [hS,hfac,Finset.prod_mul_distrib]
    have hprod (g : Fin 3 → ℂ) : (∏ i, g i) = g 0*(g 1*g 2) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
      rfl
    simp only [q₀, hprod, sub_zero]
    ring
  let e (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
  let g := ∏ i, b i^(p i+1)
  let N : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ₄ i))^(e i).toNat
  have hr₀ (i : Fin 3) : x^2 ≠ ρ i := by
    intro he
    exact hf₀ i (by rw [hfac,he,sub_self,mul_zero])
  have hreg (i : Fin 4) (_ : i ∈ Finset.univ) : x^2 ≠ ρ₄ i :=
    Fin.cases (motive := fun i => x^2 ≠ ρ₄ i) hx₂ hr₀ i
  have hr : N.eval (x^2)/(∏ i, (x^2-ρ₄ i)^(-(e i)).toNat) =
      (x^2)^j * (∏ i, (f i (x^2))^(p i+1)) := by
    rw [split_zpow_polynomial ρ₄ e g (x^2), Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ 0 = 0 from rfl,sub_zero]
    simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib]
    dsimp [g,ρ₄]
    ring
  -- The reciprocal and affine changes use the specified ordering of the roots.
  have hab : ρ 0 ≠ ρ 1 := hi.ne (by decide)
  have hac : ρ 0 ≠ ρ 2 := hi.ne (by decide)
  have hbc : ρ 1 ≠ ρ 2 := hi.ne (by decide)
  have hAB : B-A ≠ 0 := sub_ne_zero.mpr (fun h => hab (inv_injective h.symm))
  have hav : v ≠ 0 := by
    intro he
    change ((x^2)⁻¹-A)/(B-A) = 0 at he
    exact hr₀ 0 (inv_injective (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hAB)))
  let T := (Finset.univ.filter fun i : Fin 4 => ρ₄ i ≠ 0).insertNone
  let τ (i : Option (Fin 4)) := i.elim 0 fun j => (ρ₄ j)⁻¹
  have hPi (i : Option (Fin 4)) (hiT : i ∈ T) :
      U (τ i)*(1-U (τ i))*(1-k*U (τ i)) ≠ 0 → 1-(U (τ i))⁻¹*v ∈ Complex.slitPlane := by
    cases i with
    | none =>
      intro _
      have h : 1-(U 0)⁻¹*v = ρ 0/x^2 := by
        change 1-((0-A)/(B-A))⁻¹*(((x^2)⁻¹-A)/(B-A)) = _
        have hA : A ≠ 0 := inv_ne_zero (hn 0)
        rw [← show A⁻¹ = ρ 0 from inv_inv _]
        field_simp [hAB, hA, hx]
        ring
      change 1-(U 0)⁻¹*v ∈ Complex.slitPlane
      rw [h]
      exact hp
    | some i =>
      intro h
      have hmem := (Finset.mem_filter.mp (Finset.some_mem_insertNone.mp hiT)).2
      have he : U (τ (some i))*(1-U (τ (some i)))*(1-k*U (τ (some i))) = 0 := by
        refine Fin.cases (motive := fun i => ρ₄ i ≠ 0 →
          U (τ (some i))*(1-U (τ (some i)))*(1-k*U (τ (some i))) = 0) ?_ ?_ i hmem
        · simp [ρ₄]
        · intro l _
          fin_cases l
          · change U A*(1-U A)*(1-k*U A) = 0
            have he : U A = 0 := by change (A-A)/(B-A) = _; simp
            rw [he,zero_mul,zero_mul]
          · change U B*(1-U B)*(1-k*U B) = 0
            have he : U B = 1 := by change (B-A)/(B-A) = _; exact div_self hAB
            rw [he,sub_self,mul_zero,zero_mul]
          · change U C*(1-U C)*(1-k*U C) = 0
            have he : k*U C = 1 := by
              change (B-A)/(C-A)*((C-A)/(B-A)) = 1
              rw [div_mul_div_comm,mul_comm (B-A),div_self (mul_ne_zero
                (sub_ne_zero.mpr (fun h => hac (inv_injective h.symm))) hAB)]
            rw [he,sub_self,mul_zero]
      exact (h he).elim
  have chart := complex_split_quartic_hermite_primitive (S := Finset.univ)
    (ρ := ρ₄) (hn 0) (hn 1) (hn 2) hab hac hbc (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
    hY₀ hdY hSq (fun i _ l _ hil => hρ.ne hil) hreg (fun i => (-(e i)).toNat) N
  simp only [sub_zero,zero_add,zero_sub] at chart
  obtain ⟨D,c₀,c₁,R,hD,hF⟩ := chart hav hv1 hvk hPi
  rw [hr,hY] at hF
  refine ⟨D,c₀,c₁,R,hD,(square_pullback_even j hx hy hF).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_⟩
  · simp only [q,mul_neg, neg_mul]
    rfl
  · have hh (i : Fin 3) := complex_binomial_half_order (hf₀ i) (p i)
    change x^(2*j)*(∏ i, (f i (x^2))^(p i+1))/y (x^2) = _
    simp only [← mul_div_assoc, hh, Finset.prod_div_distrib, y, f]

theorem complex_three_radical_affine_sheet {x : ℂ} (a b : Fin 3 → ℂ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let Y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
    Y (x^2) ≠ 0 ∧ DifferentiableAt ℂ Y (x^2) ∧
      (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*((t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
  intro ρ Y
  let f (i : Fin 3) (t : ℂ) := a i+b i*t
  have hfac (i : Fin 3) (t : ℂ) : f i t = b i*(t-ρ i) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hY : DifferentiableAt ℂ Y (x^2) := by
    have hdR (i : Fin 3) : DifferentiableAt ℂ (fun t => ComplexFunctions.sqrt (f i t)) (x^2) := by
      have hlin : HasStrictDerivAt (f i) (b i) (x^2) := by
        simpa [f, add_comm] using ((hasStrictDerivAt_id (x^2)).const_mul (b i)).add_const (a i)
      exact (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hlin (hsl i)).hasDerivAt.differentiableAt
    have hf : Y = fun t => ComplexFunctions.sqrt (f 0 t)*
        (ComplexFunctions.sqrt (f 1 t)*ComplexFunctions.sqrt (f 2 t)) := by
      funext t
      dsimp only [Y,f]
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
      rfl
    rw [hf]
    exact (hdR 0).mul ((hdR 1).mul (hdR 2))
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*((t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
    apply Filter.Eventually.of_forall
    intro t
    change (∏ i, ComplexFunctions.sqrt (f i t))^2 = _
    simp only [← Finset.prod_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,hfac,Finset.prod_mul_distrib]
    congr 1
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    exact (mul_assoc _ _ _).symm
  exact ⟨Finset.prod_ne_zero_iff.mpr fun i _ => OSR.SymbolicDerivative.FnC.sqrt_ne_zero (hsl i),hY,hSq⟩

/-- For even source weight, a bounded rational coefficient at old infinity
leaves only branch poles in the reciprocal cubic. An affine permutation
then selects F/E at every regular nonzero source point. -/
theorem complex_three_binomial_even_branch_poles {x : ℂ} (hx : x ≠ 0)
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ) (hb : ∀ i, b i ≠ 0)
    (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective (Fin.cases (0 : ℂ) fun i : Fin 3 => -(a i)/(b i)))
    (hdeg : j+∑ i, (p i+1) ≤ 0) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*∏ i, ComplexFunctions.sqrt (a i+b i*t)
    let Z (v : ℂ) := v^2*Y v⁻¹
    let q := (∏ i, b i)*(-ρ 0)*(-ρ 1)*(-ρ 2)
    ∃ A B C : ℂ, ∃ (D : ℂ → ℂ) (F E : ℂ),
      HasDerivAt (fun t => -(2 : ℂ)⁻¹ *
        complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
          A B C q (x^2)⁻¹ Z D F E (t^2)⁻¹)
        (x^(2*j)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  intro ρ Y Z q
  let y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
  let ρ₄ : Fin 4 → ℂ := Fin.cases 0 ρ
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
  have hN : N.natDegree ≤ ∑ i, n i := by
    have h₁ : N.natDegree ≤ ∑ i : Fin 4, (e i).toNat := by
      refine (natDegree_mul_le ..).trans ?_
      rw [natDegree_C,zero_add]
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    have ht (i : Fin 4) : (↑(e i).toNat : ℤ) = e i + ↑(n i) := by
      have he := (e i).toNat_sub_toNat_neg
      change (↑(e i).toNat : ℤ) - ↑(n i) = e i at he
      omega
    refine h₁.trans (Int.ofNat_le.mp ?_)
    push_cast
    simp only [ht, Finset.sum_add_distrib]
    have he : (∑ i, e i) ≤ 0 := by simpa [e,Fin.sum_univ_succ] using hdeg
    omega
  have hr : N.eval (x^2)/(∏ i, (x^2-ρ₄ i)^n i) = (x^2)^j * ∏ i, (a i+b i*x^2)^(p i+1) := by
    rw [split_zpow_polynomial ρ₄ e g (x^2), Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ 0 = 0 from rfl,sub_zero,hfac,mul_zpow,Finset.prod_mul_distrib]
    simp only [g,ρ₄,Fin.cases_succ]
    ring
  obtain ⟨A,B,C,_,D,F,E,_,h⟩ := complex_branch_poles_split_quartic_primitive
    (s := 0) (a := ρ 0) (b := ρ 1) (c := ρ 2)
    (hρ.ne (show (1 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 0 by decide))
    (hρ.ne (show (3 : Fin 4) ≠ 0 by decide)) (hρ.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 4) ≠ 3 by decide)) (hρ.ne (show (2 : Fin 4) ≠ 3 by decide))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) (hY ▸ mul_ne_zero hx hy) hYd hSq
    (fun i _ k _ hik => hρ.ne hik) (fun i _ => hreg i) (fun i _ => hB i) n N hN
  rw [hr,hY] at h
  refine ⟨A,B,C,D,F,E,(square_pullback_even j hx hy h).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_⟩
  · simp only [q,Z,sub_zero,zero_sub,zero_add,neg_mul,mul_neg]
  · simp only [← mul_div_assoc, Finset.prod_div_distrib, y, complex_binomial_half_order (Complex.slitPlane_ne_zero (hsl _))]

/-- The odd-weight case gives an affine cubic. A monomial denominator at
zero is kept only when the square-substituted order is negative. In
particular, a regular point `x=0` does not need a reciprocal chart. If
the weight pole meets a branch, collect the orders before reduction. -/
theorem complex_three_binomial_odd_primitive {x : ℂ}
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hj : j < 0 → x ≠ 0)
    (hρ : Function.Injective (fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let ρ₄ (i : Fin 4) : ℂ := Fin.cases 0 ρ i
    let A := ρ 0
    let B := ρ 1
    let C := ρ 2
    let U := cubicLegendreCoordinate A B
    let u := U (x^2)
    let k := (B-A)/(C-A)
    let Y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
    let e (i : Fin 4) : ℤ := Fin.cases j (fun k : Fin 3 => p k+1) i
    let T := (Finset.univ.image ρ₄).filter fun v => (∑ i : Fin 4 with ρ₄ i = v, e i) < 0
    1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (j < 0 → A ≠ 0 → B ≠ 0 → C ≠ 0 → x^2/A ∈ Complex.slitPlane) →
    ∃ (D : ℂ → ℂ) (c₀ c₁ : ℂ) (R : ℂ → ℂ), RationalGerm u D ∧
      HasDerivAt (fun t => (2 : ℂ)⁻¹*
        complexSplitCubicPrimitive T id R A B C (∏ i, b i) (x^2) Y D c₀ c₁ (t^2))
        (x^(2*j+1)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  classical
  intro ρ ρ₄ A B C U u k Y e T hu1 huk hp
  let f (i : Fin 3) (t : ℂ) := a i+b i*t
  have hfac (i : Fin 3) (t : ℂ) : f i t = b i*(t-ρ i) := by
    change a i+b i*t = b i*(t- (-(a i)/(b i)))
    field_simp [hb i]
    ring
  have hf₀ (i : Fin 3) : f i (x^2) ≠ 0 := Complex.slitPlane_ne_zero (hsl i)
  have hr₀ (i : Fin 3) : x^2 ≠ ρ i := by
    intro he
    exact hf₀ i (by rw [hfac,he,sub_self,mul_zero])
  obtain ⟨_,hY,hSq⟩ := complex_three_radical_affine_sheet a b hb hsl
  have hab : A ≠ B := hρ.ne (by decide)
  have hac : A ≠ C := hρ.ne (by decide)
  have hbc : B ≠ C := hρ.ne (by decide)
  have hd : B-A ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu : u ≠ 0 := by
    intro he
    change (x^2-A)/(B-A) = 0 at he
    exact hr₀ 0 (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hd))
  have hPi (v : ℂ) (hv : v ∈ T) :
      U v*(1-U v)*(1-k*U v) ≠ 0 → 1-(U v)⁻¹*u ∈ Complex.slitPlane := by
    intro h
    have hA : v ≠ A := by
      rintro rfl
      have he : U A = 0 := by simp [U,cubicLegendreCoordinate]
      exact h (by rw [he,zero_mul,zero_mul])
    have hB : v ≠ B := by
      rintro rfl
      have he : U B = 1 := by exact div_self hd
      exact h (by rw [he,sub_self,mul_zero,zero_mul])
    have hC : v ≠ C := by
      rintro rfl
      have he : k*U C = 1 := by
        change (B-A)/(C-A)*((C-A)/(B-A)) = 1
        rw [div_mul_div_comm,mul_comm (B-A),div_self (mul_ne_zero (sub_ne_zero.mpr hac.symm) hd)]
      exact h (by rw [he,sub_self,mul_zero])
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · exact (hA rfl).elim
      · exact (hB rfl).elim
      · exact (hC rfl).elim
    subst i
    have hS : (Finset.univ.filter fun i : Fin 4 => ρ₄ i = 0) = {0} := by
      ext l
      fin_cases l
      · simp [ρ₄]
      · simp [show ρ₄ (1 : Fin 4) = ρ 0 from rfl, show ρ 0 ≠ 0 from hA.symm]
      · simp [show ρ₄ (2 : Fin 4) = ρ 1 from rfl, show ρ 1 ≠ 0 from hB.symm]
      · simp [show ρ₄ (3 : Fin 4) = ρ 2 from rfl, show ρ 2 ≠ 0 from hC.symm]
    have hj' := (Finset.mem_filter.mp hv).2
    change (∑ i ∈ Finset.univ.filter fun i : Fin 4 => ρ₄ i = 0, e i) < 0 at hj'
    rw [hS,Finset.sum_singleton] at hj'
    change 1-(U 0)⁻¹*u ∈ Complex.slitPlane
    have he : 1-(U 0)⁻¹*u = x^2/A := by
      change 1-((0-A)/(B-A))⁻¹*((x^2-A)/(B-A)) = _
      field_simp [hd, show A ≠ 0 from hA.symm]
      ring
    rw [he]
    exact hp hj' hA.symm hB.symm hC.symm
  have hreg (i : Fin 4) : e i < 0 → x^2 ≠ ρ₄ i := by
    refine Fin.cases (motive := fun i => e i < 0 → x^2 ≠ ρ₄ i) ?_ (fun l _ => hr₀ l) i
    exact fun h => pow_ne_zero 2 (hj h)
  let g := ∏ i, b i^(p i+1)
  have hr : g*(∏ i, (x^2-ρ₄ i)^e i) = (x^2)^j*(∏ i, (f i (x^2))^(p i+1)) := by
    rw [Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ 0 = 0 from rfl,show ∀ i : Fin 3, ρ₄ i.succ = ρ i from fun _ => rfl,sub_zero]
    simp_rw [hfac,mul_zpow,Finset.prod_mul_distrib]
    dsimp [g]
    ring
  obtain ⟨D,c₀,c₁,R,hD,hF⟩ := complex_collected_cubic_primitive Finset.univ ρ₄
    hab hac hbc (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) hY hSq e g
    (fun i _ => hreg i) hu hu1 huk hPi
  rw [hr,mul_div_assoc] at hF
  refine ⟨D,c₀,c₁,R,hD,(square_pullback_odd j hF).congr_deriv ?_⟩
  have hh (i : Fin 3) := complex_binomial_half_order (hf₀ i) (p i)
  change x^(2*j+1)*((∏ i, f i (x^2)^(p i+1))/Y (x^2)) = _
  simp only [hh, Finset.prod_div_distrib, Y, f]

/-- For nonnegative odd weight, all finite poles are branch poles. The
complex affine chart may be chosen at any regular source point, including
zero, and the result has no third-kind contribution. -/
theorem complex_three_binomial_nonnegative_odd_primitive {x : ℂ}
    (a b : Fin 3 → ℂ) (j : ℕ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective (fun i : Fin 3 => -(a i)/(b i))) :
    let ρ (i : Fin 3) := -(a i)/(b i)
    let Y (t : ℂ) := ∏ i, ComplexFunctions.sqrt (a i+b i*t)
    ∃ A B C : ℂ, (∀ t, (t-ρ 0)*(t-ρ 1)*(t-ρ 2) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ), RationalGerm (cubicLegendreCoordinate A B (x^2)) D ∧
        HasDerivAt (fun t => (2 : ℂ)⁻¹*
          complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
            A B C (∏ i, b i) (x^2) Y D F E (t^2))
          (x^(2*(j : ℤ)+1)*∏ i, (a i+b i*x^2)^((1/2 : ℂ)+(p i : ℂ))) x := by
  intro ρ Y
  let e (i : Fin 3) := p i+1
  let n (i : Fin 3) := (-(e i)).toNat
  let g := ∏ i, b i^(e i)
  let M : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 3, (X-Polynomial.C (ρ i))^(e i).toNat
  let N := X^j * M
  obtain ⟨hY₀,hY,hSq⟩ := complex_three_radical_affine_sheet a b hb hsl
  have hbranch (i : Fin 3) (_ : i ∈ Finset.univ) : ρ i = ρ 0 ∨ ρ i = ρ 1 ∨ ρ i = ρ 2 := by
    fin_cases i <;> simp
  obtain ⟨A,B,C,he,D,F,E,hD,hF⟩ := complex_branch_poles_split_cubic_primitive
    (s := Finset.univ) (ρ := ρ) (Y := Y) (x := x^2) (q := ∏ i : Fin 3, b i)

    (hρ.ne (show (0 : Fin 3) ≠ 1 by decide)) (hρ.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 3) ≠ 2 by decide)) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
    hY₀ hY hSq hρ.injOn hbranch n N
  have hfac (i : Fin 3) : a i+b i*x^2 = b i*(x^2-ρ i) := by
    dsimp [ρ]
    field_simp [hb i]
    ring
  have hR : N.eval (x^2) / (∏ i, (x^2-ρ i)^n i) =
      (x^2)^(j : ℤ)*(∏ i, (a i+b i*x^2)^e i) := by
    rw [show N.eval (x^2) = (x^2)^j * M.eval (x^2) by simp [N], mul_div_assoc]
    rw [show M.eval (x^2) / (∏ i, (x^2-ρ i)^n i) = _ from split_zpow_polynomial ρ e g (x^2)]
    simp only [zpow_natCast,hfac,mul_zpow,Finset.prod_mul_distrib,g,mul_assoc]
  rw [hR,mul_div_assoc] at hF
  refine ⟨A,B,C,he,D,F,E,hD,(square_pullback_odd (j : ℤ) hF).congr_deriv ?_⟩
  have hs (i : Fin 3) := complex_binomial_half_order (Complex.slitPlane_ne_zero (hsl i)) (p i)
  change x^(2*(j : ℤ)+1)*((∏ i, (a i+b i*x^2)^e i)/Y (x^2)) = _
  simp only [hs,Finset.prod_div_distrib,e,Y]

theorem complex_two_radical_even_sheet {x : ℂ} (hx : x ≠ 0)
    (a b c d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane) :
    let ρ : Fin 3 → ℂ := ![0,-a/b,-c/d]
    let y (t : ℂ) := ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t)
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*y t
    Y (x^2) = x*y (x^2) ∧ y (x^2) ≠ 0 ∧ DifferentiableAt ℂ Y (x^2) ∧
      (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (b*d)*((t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
  intro ρ y Y
  let U (t : ℂ) := a+b*t
  let V (t : ℂ) := c+d*t
  have hUf (t : ℂ) : U t = b*(t-ρ 1) := by
    change a+b*t = b*(t-(-a/b))
    field_simp [hb]
    ring
  have hVf (t : ℂ) : V t = d*(t-ρ 2) := by
    change c+d*t = d*(t-(-c/d))
    field_simp [hd]
    ring
  have hx₂ : x^2 ≠ 0 := pow_ne_zero _ hx
  have hY : Y (x^2) = x*y (x^2) := by
    change x*ComplexFunctions.sqrt (x^2/x^2)*y (x^2) = _
    rw [div_self hx₂, OSR.Toolkit.complex_sqrt_one, mul_one]
  have hy : y (x^2) ≠ 0 := mul_ne_zero (OSR.SymbolicDerivative.FnC.sqrt_ne_zero hU)
    (OSR.SymbolicDerivative.FnC.sqrt_ne_zero hV)
  have hYd : DifferentiableAt ℂ Y (x^2) := by
    have hlin : HasStrictDerivAt (fun t : ℂ => t/x^2) (x^2)⁻¹ (x^2) := by
      simpa [div_eq_mul_inv,mul_comm] using (hasStrictDerivAt_id (x^2)).const_mul (x^2)⁻¹
    have hsl : x^2/x^2 ∈ Complex.slitPlane := by
      rw [div_self hx₂]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hU' : HasStrictDerivAt U b (x^2) := by
      simpa [U,add_comm] using ((hasStrictDerivAt_id (x^2)).const_mul b).add_const a
    have hV' : HasStrictDerivAt V d (x^2) := by
      simpa [V,add_comm] using ((hasStrictDerivAt_id (x^2)).const_mul d).add_const c
    have h₀ := (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hlin hsl).hasDerivAt.differentiableAt.const_mul x
    have h₁ := (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hU' hU).hasDerivAt.differentiableAt
    have h₂ := (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hV' hV).hasDerivAt.differentiableAt
    exact h₀.mul (h₁.mul h₂)
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (b*d)*((t-ρ 0)*(t-ρ 1)*(t-ρ 2)) := by
    apply Filter.Eventually.of_forall
    intro t
    have he : x^2*(t/x^2) = t := by field_simp [hx₂]
    change (x*ComplexFunctions.sqrt (t/x^2)*(ComplexFunctions.sqrt (U t)*ComplexFunctions.sqrt (V t)))^2 = _
    simp only [mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,he,hUf,hVf,show ρ 0 = 0 from rfl,sub_zero]
    ring
  exact ⟨hY,hy,hYd,hSq⟩

/-- Two half-orders at distinct nonzero roots, with even monomial weight
and no other factor. The pole at zero, if present, is a branch pole.
A branch permutation therefore gives an F/E primitive at every regular
nonzero source point, including when `x²` is on the principal cut. -/
theorem complex_two_radical_even_branch_poles {x : ℂ} (hx : x ≠ 0)
    (a b c d : ℂ) (j p q : ℤ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hρ : Function.Injective ![(0 : ℂ),-a/b,-c/d]) :
    let ρ : Fin 3 → ℂ := ![0,-a/b,-c/d]
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*
      (ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t))
    ∃ A B C : ℂ, (∀ t, (t-ρ 0)*(t-ρ 1)*(t-ρ 2) = (t-A)*(t-B)*(t-C)) ∧
      ∃ (D : ℂ → ℂ) (F E : ℂ), RationalGerm (cubicLegendreCoordinate A B (x^2)) D ∧
        HasDerivAt (fun t => (2 : ℂ)⁻¹*
          complexSplitCubicPrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
            A B C (b*d) (x^2) Y D F E (t^2))
          (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))) x := by
  intro ρ Y
  let y (t : ℂ) := ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t)
  let e : Fin 3 → ℤ := ![j,p+1,q+1]
  let n (i : Fin 3) := (-(e i)).toNat
  let g := b^(p+1)*d^(q+1)
  let N : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 3, (X-Polynomial.C (ρ i))^(e i).toNat
  obtain ⟨hY,hy,hYd,hSq⟩ := complex_two_radical_even_sheet hx a b c d hb hd hU hV
  change Y (x^2) = x*y (x^2) at hY
  have hY₀ : Y (x^2) ≠ 0 := by rw [hY]; exact mul_ne_zero hx hy
  have hbranch (i : Fin 3) (_ : i ∈ Finset.univ) : ρ i = ρ 0 ∨ ρ i = ρ 1 ∨ ρ i = ρ 2 := by
    fin_cases i <;> simp
  obtain ⟨A,B,C,he,D,F,E,hD,hF⟩ := complex_branch_poles_split_cubic_primitive
    (s := Finset.univ) (ρ := ρ) (x := x^2) (Y := Y)
    (hρ.ne (show (0 : Fin 3) ≠ 1 by decide)) (hρ.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hρ.ne (show (1 : Fin 3) ≠ 2 by decide)) (mul_ne_zero hb hd) hY₀ hYd hSq hρ.injOn hbranch n N
  have hU' : a+b*x^2 = b*(x^2-ρ 1) := by
    change a+b*x^2 = b*(x^2-(-a/b))
    field_simp [hb]
    ring
  have hV' : c+d*x^2 = d*(x^2-ρ 2) := by
    change c+d*x^2 = d*(x^2-(-c/d))
    field_simp [hd]
    ring
  have hR : N.eval (x^2) / (∏ i, (x^2-ρ i)^n i) =
      (x^2)^j*((a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)) := by
    rw [show N.eval (x^2) / (∏ i, (x^2-ρ i)^n i) = _ from split_zpow_polynomial ρ e g (x^2)]
    rw [Fin.prod_univ_three]
    change g*((x^2-0)^j*(x^2-ρ 1)^(p+1)*(x^2-ρ 2)^(q+1)) = _
    rw [hU',hV']
    simp only [sub_zero,mul_zpow,g]
    ring
  rw [hR,hY] at hF
  refine ⟨A,B,C,he,D,F,E,hD,(square_pullback_even j hx hy hF).congr_deriv ?_⟩
  rw [complex_binomial_half_order (Complex.slitPlane_ne_zero hU) p,
    complex_binomial_half_order (Complex.slitPlane_ne_zero hV) q]
  simp only [div_eq_mul_inv,mul_inv,y]
  ring

/-- Two half-orders and an even monomial weight give an affine cubic with
zero as its first branch. An integer-order third binomial contributes a
possible nonbranch pole, but its zero is allowed for nonnegative order. -/
theorem complex_two_radical_even_primitive {x : ℂ} (hx : x ≠ 0)
    (a b c d e f : ℂ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : r < 0 → e+f*x^2 ≠ 0) (hinj : Function.Injective ![(0 : ℂ), -a/b, -c/d]) :
    let ρ : Fin 4 → ℂ := ![0, -a/b, -c/d, -e/f]
    let E : Fin 4 → ℤ := ![j,p+1,q+1,r]
    let M (v : ℂ) := ∑ i : Fin 4 with ρ i = v, E i
    let T := (Finset.univ.image ρ).filter fun v => M v < 0
    let u := cubicLegendreCoordinate 0 (ρ 1) (x^2)
    let k := ρ 1/ρ 2
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*
      (ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t))
    1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (ρ 3 ∈ T → ρ 3 ≠ 0 → ρ 3 ≠ ρ 1 → ρ 3 ≠ ρ 2 → 1-x^2/ρ 3 ∈ Complex.slitPlane) →
    ∃ (D : ℂ → ℂ) (c₀ c₁ : ℂ) (R : ℂ → ℂ), RationalGerm u D ∧
      HasDerivAt (fun t => (2 : ℂ)⁻¹*
        complexSplitCubicPrimitive T id R 0 (ρ 1) (ρ 2) (b*d) (x^2) Y D c₀ c₁ (t^2))
        (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*
          (c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*(e+f*x^2)^r) x := by
  classical
  intro ρ E M T u k Y hu1 huk hp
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
  let L := cubicLegendreCoordinate 0 (ρ 1)
  have hu : u ≠ 0 := by
    change (x^2-0)/(ρ 1-0) ≠ 0
    simpa only [sub_zero] using div_ne_zero hx₂ h₁.symm
  have hPi (v : ℂ) : v ∈ T →
      L v*(1-L v)*(1-k*L v) ≠ 0 → 1-(L v)⁻¹*u ∈ Complex.slitPlane := by
    intro hv hn
    have h0 : v ≠ 0 := by
      rintro rfl
      exact hn (by simp [L,cubicLegendreCoordinate])
    have h1 : v ≠ ρ 1 := by
      rintro rfl
      have he : L (ρ 1) = 1 := by simp [L,cubicLegendreCoordinate,h₁.symm]
      exact hn (by rw [he,sub_self,mul_zero,zero_mul])
    have h2 : v ≠ ρ 2 := by
      rintro rfl
      have he : k*L (ρ 2) = 1 := by
        change ρ 1/ρ 2*((ρ 2-0)/(ρ 1-0)) = 1
        simp only [sub_zero,div_mul_div_comm,mul_comm (ρ 1),div_self (mul_ne_zero h₂.symm h₁.symm)]
      exact hn (by rw [he,sub_self,mul_zero])
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    have hi : i = 3 := by
      fin_cases i
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · rfl
    subst i
    have he : (L (ρ 3))⁻¹*u = x^2/ρ 3 := by
      change ((ρ 3-0)/(ρ 1-0))⁻¹*((x^2-0)/(ρ 1-0)) = _
      simp only [sub_zero,inv_div]
      field_simp [h₁.symm,h0]
    rw [he]
    exact hp hv h0 h1 h2
  let g := b^(p+1)*d^(q+1)*f^r
  have hr : g*(∏ i, (x^2-ρ i)^E i) =
      (x^2)^j*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change g*((x^2-0)^j*((x^2-ρ 1)^(p+1)*((x^2-ρ 2)^(q+1)*(x^2-ρ 3)^r))) = _
    rw [hUf,hVf,hWf]
    simp only [mul_zpow,sub_zero,g]
    ring
  have chart := complex_collected_cubic_primitive (Y := Y) Finset.univ ρ
    h₁ h₂ h₁₂ (mul_ne_zero hb hd) hYd hSq E g (fun i _ => hreg i)
  simp only [sub_zero] at chart
  obtain ⟨D,c₀,c₁,R,hD,hF⟩ := chart hu hu1 huk hPi
  rw [hr,hY] at hF
  refine ⟨D,c₀,c₁,R,hD,(square_pullback_even j hx hy hF).congr_deriv ?_⟩
  rw [complex_binomial_half_order (Complex.slitPlane_ne_zero hU) p,
    complex_binomial_half_order (Complex.slitPlane_ne_zero hV) q]
  change x^(2*j)*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r)/y (x^2) = _
  simp only [div_eq_mul_inv,mul_inv,y,U,V,W]
  ring

private theorem complex_binomial_root_near_one {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ∀ᶠ u in 𝓝 (1 : ℂ), ComplexFunctions.sqrt (a*u) = ComplexFunctions.sqrt a*ComplexFunctions.sqrt u := by
  let A (u : ℂ) := ComplexFunctions.sqrt (a*u)
  let G (u : ℂ) := ComplexFunctions.sqrt u
  have hA : ContinuousAt A 1 := by
    exact (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp
      ((hasStrictDerivAt_id 1).const_mul a) (by simpa using ha)).hasDerivAt.continuousAt
  have hG : ContinuousAt G 1 :=
    (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id 1)
      Complex.one_mem_slitPlane).hasDerivAt.continuousAt
  have hG₀ : G 1 ≠ 0 := by simp [G,OSR.Toolkit.complex_sqrt_one]
  have he : ∀ᶠ u in 𝓝 (1 : ℂ), (A u/G u)^2 = a := by
    filter_upwards [continuousAt_id.eventually_ne one_ne_zero] with u hu
    rw [div_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,OSR.SymbolicDerivative.FnC.sqrt_sq]
    exact mul_div_cancel_right₀ _ hu
  filter_upwards [OSR.Toolkit.eventually_eq_of_sq (hA.div hG hG₀) he (Complex.slitPlane_ne_zero ha),
    hG.eventually_ne hG₀] with u hu hn
  change A u = ComplexFunctions.sqrt a*G u
  apply (div_eq_iff hn).mp
  simpa [A,G,OSR.Toolkit.complex_sqrt_one] using hu

/-- Two half-order binomials with a nonnegative even weight at the
original origin. The third binomial is integral and may be constant or
meet either branch. The fixed signed amplitude is `x/Sqrt[-a/b]`. -/
theorem complex_two_radical_even_near_zero (a b c d e f : ℂ) (j : ℕ) (p q r : ℤ)
    (ha : a ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane)
    (hb : b ≠ 0) (hd : d ≠ 0) (hgap : a*d ≠ b*c) (he : r < 0 → e ≠ 0) :
    let τ := -a/b
    let k := τ/(-c/d)
    let s := ComplexFunctions.sqrt τ
    let ρ : Fin 4 → ℂ := ![0, 1, k⁻¹, if f = 0 then 0 else -e/(f*τ)]
    let E : Fin 4 → ℤ := ![(j : ℤ),p+1,q+1,if f = 0 then 0 else r]
    let T := (Finset.univ.image ρ).filter fun v => (∑ i : Fin 4 with ρ i = v, E i) < 0
    ∃ (B : ℂ → ℂ) (c₀ c₁ : ℂ) (R : ℂ → ℂ), RationalGerm 0 B ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt (fun t =>
        (s/(ComplexFunctions.sqrt a*ComplexFunctions.sqrt c))*
          complexSignedLegendrePrimitive T id R k B c₀ c₁ (t/s))
        (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*(e+f*x^2)^r) x := by
  intro τ k s ρ E T
  have ha₀ := Complex.slitPlane_ne_zero ha
  have hc₀ := Complex.slitPlane_ne_zero hc
  have hτ : τ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₀) hb
  have hξ : -c/d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc₀) hd
  have hk : k ≠ 0 := div_ne_zero hτ hξ
  have hk₁ : k ≠ 1 := by
    intro h
    have hh : -a/b = -c/d := (div_eq_one_iff_eq hξ).mp h
    have hh' := (div_eq_div_iff hb hd).mp hh
    apply hgap
    linear_combination -hh'
  have hs₂ : s^2 = τ := OSR.SymbolicDerivative.FnC.sqrt_sq _
  have hs : s ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp (hs₂ ▸ hτ)
  let g := τ^j*(b*τ)^(p+1)*(d*τ)^(q+1)*(if f = 0 then e else (f*τ))^r
  let M (v : ℂ) := ∑ i : Fin 4 with ρ i = v, E i
  let n (v : ℂ) := (-(M v)).toNat
  let N : Polynomial ℂ := C g * ∏ v ∈ Finset.univ.image ρ, (X-C v)^(M v).toNat
  have hreg₀ (i : Fin 4) : E i < 0 → (0 : ℂ) ≠ ρ i := by
    fin_cases i
    · exact fun hi => ((Int.natCast_nonneg j).not_gt hi).elim
    · exact fun _ => zero_ne_one
    · exact fun _ => Ne.symm (inv_ne_zero hk)
    · by_cases hf : f = 0
      · simp [ρ,E,hf]
      · intro h
        have hn : r < 0 := by simpa [E,hf] using h
        simpa [ρ,hf] using (Ne.symm (div_ne_zero (neg_ne_zero.mpr (he hn)) (mul_ne_zero hf hτ)))
  have hsplit₀ := split_collected_zpow_polynomial Finset.univ ρ E g 0 (fun i _ => hreg₀ i)
  obtain ⟨B,c₀,c₁,R,hB,_,hF⟩ := complex_legendre_hermite_near_zero T id hk hk₁
    (fun _ _ _ _ h => h) (fun v hv => Ne.symm (hsplit₀.1 v hv)) n N
  let w (t : ℂ) := t/s
  have dw (t : ℂ) : HasDerivAt w s⁻¹ t := by simpa [w,id_eq] using (hasDerivAt_id t).div_const s
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    simpa only [show w 0 = 0 by simp [w]] using (dw 0).continuousAt.tendsto
  have hu : Tendsto (fun t => w t^2) (𝓝 0) (𝓝 0) := by
    have hsq : Tendsto (fun u : ℂ => u^2) (𝓝 0) (𝓝 0) := by
      have hc' : ContinuousAt (fun u : ℂ => u^2) 0 := continuousAt_id.pow 2
      simpa only [zero_pow two_ne_zero] using hc'.tendsto
    exact hsq.comp hw
  have hreg : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i : Fin 4, E i < 0 → u ≠ ρ i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : E i < 0
    · exact (continuousAt_id.eventually_ne (hreg₀ i hi)).mono fun _ hn _ => hn
    · exact .of_forall fun _ h => (hi h).elim
  have ht (t : ℂ) : τ*w t^2 = t^2 := by
    rw [← hs₂]
    dsimp [w]
    field_simp [hs]
  have hU (t : ℂ) : a+b*t^2 = b*τ*(w t^2-1) := by
    rw [← ht t]
    have hba : b*τ = -a := by dsimp [τ]; field_simp [hb]
    linear_combination hba
  have hV (t : ℂ) : c+d*t^2 = d*τ*(w t^2-k⁻¹) := by
    rw [← ht t]
    have hdc : d*τ*k⁻¹ = -c := by dsimp [k]; field_simp [hτ,hd]
    linear_combination hdc
  have hkf : d*τ = -c*k := by dsimp [k]; field_simp [hd,hc₀]
  have hUn (t : ℂ) : a+b*t^2 = a*(1-w t^2) := by
    rw [hU]
    have hba : b*τ = -a := by dsimp [τ]; field_simp [hb]
    rw [hba]
    ring
  have hVn (t : ℂ) : c+d*t^2 = c*(1-k*w t^2) := by
    rw [hV]
    rw [hkf]
    field_simp [hk]
    ring
  have ha' : Tendsto (fun t => 1-w t^2) (𝓝 0) (𝓝 1) := by simpa using tendsto_const_nhds.sub hu
  have hc' : Tendsto (fun t => 1-k*w t^2) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hu : Tendsto (fun t => k*w t^2) (𝓝 0) (𝓝 (k*0)))
  have hUa : ∀ᶠ t in 𝓝 (0 : ℂ), a+b*t^2 ≠ 0 := by
    have hcon : ContinuousAt (fun t : ℂ => a+b*t^2) 0 := by fun_prop
    exact hcon.eventually_ne (by simpa using ha₀)
  have hVc : ∀ᶠ t in 𝓝 (0 : ℂ), c+d*t^2 ≠ 0 := by
    have hcon : ContinuousAt (fun t : ℂ => c+d*t^2) 0 := by fun_prop
    exact hcon.eventually_ne (by simpa using hc₀)
  refine ⟨B,c₀,c₁,R,hB,?_⟩
  filter_upwards [hw.eventually hF,hu.eventually hreg,ha'.eventually (complex_binomial_root_near_one ha),
    hc'.eventually (complex_binomial_root_near_one hc),hUa,hVc] with t hF' hreg' hA hC htU htV
  have hsplit := (split_collected_zpow_polynomial Finset.univ ρ E g (w t^2) (fun i _ => hreg' i)).2
  change N.eval (w t^2)/(∏ i ∈ T, (w t^2-i)^n i) = _ at hsplit
  have hr : g*(∏ i, (w t^2-ρ i)^E i) =
      t^(2*j)*((a+b*t^2)^(p+1)*(c+d*t^2)^(q+1)*(e+f*t^2)^r) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    let u := w t^2
    have hm : τ^j*u^(j : ℤ) = t^(2*j) := by
      rw [zpow_natCast, ← mul_pow, ht, ← pow_mul]
    have hthird : (if f = 0 then e else f*τ)^r*(u-ρ 3)^E 3 = (e+f*t^2)^r := by
      by_cases hf : f = 0
      · simp [hf,E]
      · have hh : e+f*t^2 = (f*τ)*(u-(-e/(f*τ))) := by
          rw [← ht t]
          dsimp [u]
          field_simp [hf,hτ]
          ring
        rw [hh,mul_zpow]
        simp [ρ,E,hf]
    change g*((u-0)^(j : ℤ)*((u-1)^(p+1)*((u-k⁻¹)^(q+1)*(u-ρ 3)^E 3))) = _
    rw [sub_zero]
    rw [hU t,hV t,mul_zpow (b*τ),mul_zpow (d*τ),← hm,← hthird]
    dsimp only [u]
    unfold g
    ring
  refine ((hF'.comp t (dw t)).const_mul (s/(ComplexFunctions.sqrt a*ComplexFunctions.sqrt c))).congr_deriv ?_
  change (s/(ComplexFunctions.sqrt a*ComplexFunctions.sqrt c))*
    ((N.eval (w t^2)/(∏ i ∈ T, (w t^2-i)^n i)/
      (ComplexFunctions.sqrt (1-w t^2)*ComplexFunctions.sqrt (1-k*w t^2)))*s⁻¹) = _
  have hA' : ComplexFunctions.sqrt (a+b*t^2) =
      ComplexFunctions.sqrt a*ComplexFunctions.sqrt (1-w t^2) := by rw [hUn t]; exact hA
  have hC' : ComplexFunctions.sqrt (c+d*t^2) =
      ComplexFunctions.sqrt c*ComplexFunctions.sqrt (1-k*w t^2) := by rw [hVn t]; exact hC
  rw [hsplit,hr,complex_binomial_half_order htU p,complex_binomial_half_order htV q,hA',hC']
  simp only [div_eq_mul_inv,mul_inv]
  symm
  calc _ = (s*s⁻¹)*_ := by rw [mul_inv_cancel₀ hs,one_mul]
       _ = _ := by ring

/-- For three distinct nonconstant radical factors, the fixed substitution
`x/Sqrt[e+f*x²]` sends the third branch to infinity. The two-radical
endpoint theorem then treats the image of old infinity as a potential
ordinary finite pole. The same formula permits a constant third factor.
No choice depends on the evaluation point. -/
theorem complex_three_radical_even_near_zero (a b c d e f : ℂ) (j : ℕ) (p q r : ℤ)
    (ha : a ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) (he : e ∈ Complex.slitPlane)
    (hb : b*e-a*f ≠ 0) (hd : d*e-c*f ≠ 0) (hgap : a*d ≠ b*c) :
    let b' := b*e-a*f
    let d' := d*e-c*f
    let τ := -a/b'
    let k := τ/(-c/d')
    let s := ComplexFunctions.sqrt τ
    let h := (j : ℤ)+r+1
    let l := -h-(p+1)-(q+1)
    let ρ : Fin 4 → ℂ := ![0, 1, k⁻¹, if f = 0 then 0 else -1/((-f)*τ)]
    let E : Fin 4 → ℤ := ![(j : ℤ),p+1,q+1,if f = 0 then 0 else l]
    let T := (Finset.univ.image ρ).filter fun v => (∑ i : Fin 4 with ρ i = v, E i) < 0
    ∃ (B : ℂ → ℂ) (c₀ c₁ : ℂ) (R : ℂ → ℂ), RationalGerm 0 B ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt (fun t =>
        e^h*(s/(ComplexFunctions.sqrt a*ComplexFunctions.sqrt c))*
          complexSignedLegendrePrimitive T id R k B c₀ c₁ (t/ComplexFunctions.sqrt (e+f*t^2)/s))
        (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*(c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*
          (e+f*x^2)^((1/2 : ℂ)+(r : ℂ))) x := by
  intro b' d' τ k s h l ρ E T
  have he₀ := Complex.slitPlane_ne_zero he
  have hgap' : a*d' ≠ b'*c := by
    intro eq
    apply hgap
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show e*(a*d-b*c) = 0 by dsimp [b',d'] at eq; linear_combination eq)).resolve_left he₀
  obtain ⟨B,c₀,c₁,R,hB,hF⟩ := complex_two_radical_even_near_zero a b' c d' 1 (-f) j p q l
    ha hc hb hd hgap' (fun _ => one_ne_zero)
  let S := ComplexFunctions.sqrt
  let U (t : ℂ) := a+b*t^2
  let V (t : ℂ) := c+d*t^2
  let W (t : ℂ) := e+f*t^2
  let y (t : ℂ) := t/S (W t)
  let A (t : ℂ) := a+b'*y t^2
  let C (t : ℂ) := c+d'*y t^2
  let D (t : ℂ) := 1+(-f)*y t^2
  let Fn := OSR.SymbolicDerivative.FnC.sqrt_sq
  have line (A B t : ℂ) : HasStrictDerivAt (fun x : ℂ => A+B*x^2) (2*B*t) t := by
    convert (((hasStrictDerivAt_id t).fun_pow 2).const_mul B).const_add A using 1
    · rfl
    · simp [id_eq] <;> ring
  have root (z : ℂ) (hz : z ∈ Complex.slitPlane) : HasDerivAt S (1/(2*S z)) z :=
    (OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id z) hz).hasDerivAt
  have ns (z : ℂ) (hz : z ∈ Complex.slitPlane) : S z ≠ 0 :=
    OSR.SymbolicDerivative.FnC.sqrt_ne_zero hz
  have dy (t : ℂ) (ht : W t ∈ Complex.slitPlane) : HasDerivAt y (e/(S (W t))^3) t := by
    refine ((hasDerivAt_id t).fun_div ((root (W t) ht).comp t (line e f t).hasDerivAt) (ns _ ht)).congr_deriv ?_
    simp only [Function.comp_apply,id_eq,one_mul]
    change (S (W t)-t*(1/(2*S (W t))*(2*f*t)))/(S (W t))^2 = _
    field_simp [ns _ ht]
    rw [Fn]
    dsimp [W]
    ring
  have y₀ : y 0 = 0 := by simp [y]
  have cy : ContinuousAt y 0 := (dy 0 (by simpa [W] using he)).continuousAt
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by simpa only [y₀] using cy.tendsto
  have cW : ContinuousAt W 0 := (line e f 0).hasDerivAt.continuousAt
  have hW : ∀ᶠ t in 𝓝 0, W t ∈ Complex.slitPlane :=
    cW.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa [W] using he))
  have mat (t : ℂ) (ht : W t ≠ 0) :
      y t^2 = t^2/W t ∧ D t = e/W t ∧ A t = U t*D t ∧ C t = V t*D t := by
    have hy₂ : y t^2 = t^2/W t := by dsimp [y]; rw [div_pow,Fn]
    have hD : D t = e/W t := by dsimp [D]; rw [hy₂]; field_simp [ht]; dsimp [W]; ring
    refine ⟨hy₂,hD,?_,?_⟩
    · dsimp [A]; rw [hy₂,hD]; field_simp [ht]; dsimp [U,W,b']; ring
    · dsimp [C]; rw [hy₂,hD]; field_simp [ht]; dsimp [V,W,d']; ring
  have branch (z m n : ℂ) (hz : z ∈ Complex.slitPlane)
      (hm : ∀ᶠ t in 𝓝 0, z+n*y t^2 = (z+m*t^2)*D t) :
      ∀ᶠ t in 𝓝 0, S (z+n*y t^2)*S (W t) = S (z+m*t^2)*S e := by
    let P (t : ℂ) := S (z+n*y t^2)*S (W t)
    let Q (t : ℂ) := S (z+m*t^2)*S e
    have ca : ContinuousAt (fun t => z+n*y t^2) 0 :=
      continuousAt_const.add (continuousAt_const.mul (cy.pow 2))
    have cb : ContinuousAt (fun t : ℂ => z+m*t^2) 0 := (line z m 0).hasDerivAt.continuousAt
    have cRa : ContinuousAt S (z+n*y 0^2) := by simpa [y₀] using (root z hz).continuousAt
    have cRb : ContinuousAt S (z+m*(0 : ℂ)^2) := by simpa using (root z hz).continuousAt
    have cRw : ContinuousAt S (W 0) := by simpa [W] using (root e he).continuousAt
    have cP : ContinuousAt P 0 := (cRa.comp (f := fun t => z+n*y t^2) ca).mul (cRw.comp (f := W) cW)
    have cQ : ContinuousAt Q 0 := (cRb.comp (f := fun t : ℂ => z+m*t^2) cb).mul continuousAt_const
    have eq0 : Q 0 = S z*S e := by simp [Q]
    have hpq : P 0 = Q 0 := by simp [P,Q,y₀,W]
    have nq : Q 0 ≠ 0 := eq0 ▸ mul_ne_zero (ns _ hz) (ns _ he)
    have hQ := cQ.eventually_ne nq
    have hSq : ∀ᶠ t in 𝓝 0, (P t/Q t)^2 = 1 := by
      filter_upwards [hm,hW,hQ] with t hm ht hQ
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hQ)]
      dsimp [P,Q]
      rw [mul_pow,mul_pow,Fn,Fn,Fn,Fn,hm,(mat t (Complex.slitPlane_ne_zero ht)).2.1]
      field_simp [Complex.slitPlane_ne_zero ht]
    filter_upwards [OSR.Toolkit.eventually_eq_of_sq (cP.div cQ nq) hSq one_ne_zero,hQ] with t ht hn
    change P t = Q t
    change P t/Q t = P 0/Q 0 at ht
    simpa only [one_mul] using (div_eq_iff hn).mp (show P t/Q t = 1 by simpa only [hpq,div_self nq] using ht)
  have hA : ∀ᶠ t in 𝓝 0, S (A t)*S (W t) = S (U t)*S e := by
    apply branch a b b' ha
    filter_upwards [hW] with t ht using (mat t (Complex.slitPlane_ne_zero ht)).2.2.1
  have hC : ∀ᶠ t in 𝓝 0, S (C t)*S (W t) = S (V t)*S e := by
    apply branch c d d' hc
    filter_upwards [hW] with t ht using (mat t (Complex.slitPlane_ne_zero ht)).2.2.2
  have hU : ∀ᶠ t in 𝓝 0, U t ∈ Complex.slitPlane :=
    (line a b 0).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha))
  have hV : ∀ᶠ t in 𝓝 0, V t ∈ Complex.slitPlane :=
    (line c d 0).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hc))
  refine ⟨B,c₀,c₁,R,hB,?_⟩
  filter_upwards [hy.eventually hF,hW,hA,hC,hU,hV] with t hF' ht hA' hC' htU htV
  have hpull := ((hF'.comp t (dy t ht)).const_mul (e^h))
  simp only [Function.comp_apply,neg_eq_zero,y] at hpull
  refine (hpull.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact .of_forall fun _ => mul_assoc _ _ _
  change e^h*((y t^(2*j)*A t^((1/2 : ℂ)+(p : ℂ))*C t^((1/2 : ℂ)+(q : ℂ))*D t^l)*
    (e/(S (W t))^3)) = _
  change _ = t^(2*j)*U t^((1/2 : ℂ)+(p : ℂ))*V t^((1/2 : ℂ)+(q : ℂ))*W t^((1/2 : ℂ)+(r : ℂ))
  have w₀ := Complex.slitPlane_ne_zero ht
  have u₀ := Complex.slitPlane_ne_zero htU
  have v₀ := Complex.slitPlane_ne_zero htV
  obtain ⟨hy₂,hd',hAd,hCd⟩ := mat t w₀
  have d₀ : D t ≠ 0 := hd' ▸ div_ne_zero he₀ w₀
  have hAm : A t ≠ 0 := hAd ▸ mul_ne_zero u₀ d₀
  have hCm : C t ≠ 0 := hCd ▸ mul_ne_zero v₀ d₀
  have hyj : y t^(2*j) = t^(2*j)/(W t)^j := by rw [pow_mul,hy₂,div_pow,← pow_mul]
  have hAs : S (A t) = S (U t)*S e/S (W t) := (eq_div_iff (ns _ ht)).2 hA'
  have hCs : S (C t) = S (V t)*S e/S (W t) := (eq_div_iff (ns _ ht)).2 hC'
  have hInt : e^h*D t^(p+1)*D t^(q+1)*D t^l/(W t)^j = W t^(r+1) := by
    calc
      _ = e^h*D t^((p+1)+(q+1)+l)/(W t)^j := by
        rw [zpow_add₀ d₀ ((p+1)+(q+1)) l,zpow_add₀ d₀ (p+1) (q+1)]; ring
      _ = _ := by
        rw [show (p+1)+(q+1)+l = -h by dsimp [l]; ring,hd',div_zpow,zpow_neg,zpow_neg,inv_div_inv]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (zpow_ne_zero _ he₀)]
        rw [← zpow_natCast, ← zpow_sub₀ w₀, show h-(j : ℤ) = r+1 by dsimp [h]; ring]
  have hkernel : (S (U t)*S e/S (W t))⁻¹*(S (V t)*S e/S (W t))⁻¹*(e/(S (W t))^3) =
      (S (U t))⁻¹*(S (V t))⁻¹*(S (W t))⁻¹ := by
    field_simp [ns _ ht,ns _ htU,ns _ htV,ns _ he]
    rw [show (S e)^2 = e from Fn e]
  rw [hyj,complex_binomial_half_order hAm p,complex_binomial_half_order hCm q,
    complex_binomial_half_order u₀ p,complex_binomial_half_order v₀ q,complex_binomial_half_order w₀ r]
  simp only [S] at hAs hCs
  rw [hAs,hCs,hAd,hCd,mul_zpow (U t),mul_zpow (V t)]
  calc
    _ = (e^h*D t^(p+1)*D t^(q+1)*D t^l/(W t)^j) *
          (t^(2*j)*U t^(p+1)*V t^(q+1)) *
          ((S (U t)*S e/S (W t))⁻¹*(S (V t)*S e/S (W t))⁻¹*(e/(S (W t))^3)) := by
        simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [hInt,hkernel]; simp only [div_eq_mul_inv]; ring

end OSR.RubiExtension.Toolkit
