module

public import OSR.RubiExtension.Toolkit.ComplexSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.RubiExtension.Toolkit.RealBinomialNormalization
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Complex three-binomial pullbacks on fixed charts

For even weight the reciprocal coordinate moves the zero branch to
infinity; a pole can survive at the old infinity. For odd weight the
cubic is already affine and the monomial may contribute a pole at zero.
In both cases the given order of the binomial roots fixes the chart.
-/
namespace OSR.RubiExtension.Toolkit

open Filter Topology OSR.FractionalPower
open scoped BigOperators Classical

private theorem complex_binomial_half_order {z : ℂ} (hz : z ≠ 0) (p : ℤ) :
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
  have hY₀ : Y (x^2) ≠ 0 := hY ▸ mul_ne_zero hx hy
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

/-- The odd-weight case gives an affine cubic. A monomial denominator at
zero is kept only when the square-substituted order is negative. In
particular, a regular point `x=0` does not need a reciprocal chart. -/
theorem complex_three_binomial_odd_primitive {x : ℂ}
    (a b : Fin 3 → ℂ) (j : ℤ) (p : Fin 3 → ℤ)
    (hb : ∀ i, b i ≠ 0) (hsl : ∀ i, a i+b i*x^2 ∈ Complex.slitPlane)
    (hj : j < 0 → x ≠ 0)
    (hρ : Function.Injective (Fin.cases (0 : ℂ) fun i : Fin 3 => -(a i)/(b i))) :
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
    let T := Finset.univ.filter fun i => (-(e i)).toNat ≠ 0
    1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (j < 0 → x^2/A ∈ Complex.slitPlane) →
    ∃ (D : ℂ → ℂ) (c₀ c₁ : ℂ) (R : Fin 4 → ℂ), RationalGerm u D ∧
      HasDerivAt (fun t => (2 : ℂ)⁻¹*
        complexSplitCubicPrimitive T ρ₄ R A B C (∏ i, b i) (x^2) Y D c₀ c₁ (t^2))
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
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (∏ i, b i)*((t-A)*(t-B)*(t-C)) := by
    apply Filter.Eventually.of_forall
    intro t
    change (∏ i, ComplexFunctions.sqrt (f i t))^2 = _
    simp only [← Finset.prod_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,hfac,Finset.prod_mul_distrib]
    congr 1
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    exact (mul_assoc _ _ _).symm
  have hn (i : Fin 3) : ρ i ≠ 0 := fun h => Fin.succ_ne_zero i (hρ (show ρ₄ i.succ = ρ₄ 0 from h))
  have hi : Function.Injective ρ := fun i j h => Fin.succ_inj.mp (hρ (show ρ₄ i.succ = ρ₄ j.succ from h))
  have hab : A ≠ B := hi.ne (by decide)
  have hac : A ≠ C := hi.ne (by decide)
  have hbc : B ≠ C := hi.ne (by decide)
  have hd : B-A ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu : u ≠ 0 := by
    intro he
    change (x^2-A)/(B-A) = 0 at he
    exact hr₀ 0 (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hd))
  have hPi (i : Fin 4) (hit : i ∈ T) :
      U (ρ₄ i)*(1-U (ρ₄ i))*(1-k*U (ρ₄ i)) ≠ 0 → 1-(U (ρ₄ i))⁻¹*u ∈ Complex.slitPlane := by
    refine Fin.cases (motive := fun i => i ∈ T →
      U (ρ₄ i)*(1-U (ρ₄ i))*(1-k*U (ρ₄ i)) ≠ 0 →
      1-(U (ρ₄ i))⁻¹*u ∈ Complex.slitPlane) ?_ ?_ i hit
    · intro hmem _
      have hneg : j < 0 := by
        have h := (Finset.mem_filter.mp hmem).2
        change (-j).toNat ≠ 0 at h
        omega
      change 1-(U 0)⁻¹*u ∈ Complex.slitPlane
      have he : 1-(U 0)⁻¹*u = x^2/A := by
        change 1-((0-A)/(B-A))⁻¹*((x^2-A)/(B-A)) = _
        field_simp [hd, show A ≠ 0 from hn 0]
        ring
      rw [he]
      exact hp hneg
    · intro l _ h
      exfalso
      apply h
      fin_cases l
      · change U A*(1-U A)*(1-k*U A) = 0
        have he : U A = 0 := by change (A-A)/(B-A) = _; simp
        rw [he,zero_mul,zero_mul]
      · change U B*(1-U B)*(1-k*U B) = 0
        have he : U B = 1 := by change (B-A)/(B-A) = _; exact div_self hd
        rw [he,sub_self,mul_zero,zero_mul]
      · change U C*(1-U C)*(1-k*U C) = 0
        have he : k*U C = 1 := by
          change (B-A)/(C-A)*((C-A)/(B-A)) = 1
          rw [div_mul_div_comm,mul_comm (B-A),div_self (mul_ne_zero (sub_ne_zero.mpr hac.symm) hd)]
        rw [he,sub_self,mul_zero]
  let n (i : Fin 4) := (-(e i)).toNat
  have hreg (i : Fin 4) (hit : i ∈ T) : x^2 ≠ ρ₄ i := by
    revert hit
    refine Fin.cases (motive := fun i => i ∈ T → x^2 ≠ ρ₄ i) ?_ (fun l _ => hr₀ l) i
    intro hmem
    have hneg : j < 0 := by
      have h := (Finset.mem_filter.mp hmem).2
      change (-j).toNat ≠ 0 at h
      omega
    exact pow_ne_zero 2 (hj hneg)
  let g := ∏ i, b i^(p i+1)
  let N : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ₄ i))^(e i).toNat
  have hr : N.eval (x^2)/(∏ i ∈ T, (x^2-ρ₄ i)^n i) =
      (x^2)^j * (∏ i, (f i (x^2))^(p i+1)) := by
    have he : (∏ i ∈ T, (x^2-ρ₄ i)^n i) = ∏ i, (x^2-ρ₄ i)^n i := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : n i = 0 <;> simp [h,n] at *
    rw [he, split_zpow_polynomial ρ₄ e g (x^2), Fin.prod_univ_succ]
    simp only [e,Fin.cases_zero,Fin.cases_succ,show ρ₄ 0 = 0 from rfl,sub_zero]
    simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib]
    dsimp [g,ρ₄]
    ring
  obtain ⟨D,c₀,c₁,R,hD,hF⟩ := complex_split_cubic_hermite_primitive (s := T) (ρ := ρ₄)
    hab hac hbc (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) hY hSq hρ.injOn hreg n N hu hu1 huk hPi
  rw [hr,mul_div_assoc] at hF
  refine ⟨D,c₀,c₁,R,hD,(square_pullback_odd j hF).congr_deriv ?_⟩
  have hh (i : Fin 3) := complex_binomial_half_order (hf₀ i) (p i)
  change x^(2*j+1)*((∏ i, f i (x^2)^(p i+1))/Y (x^2)) = _
  simp only [hh, Finset.prod_div_distrib, Y, f]

/-- Two half-orders and an even monomial weight give an affine cubic with
zero as its first branch. An integer-order third binomial contributes a
possible nonbranch pole, but its zero is allowed for nonnegative order. -/
theorem complex_two_radical_even_primitive {x : ℂ} (hx : x ≠ 0)
    (a b c d e f : ℂ) (j p q r : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hU : a+b*x^2 ∈ Complex.slitPlane) (hV : c+d*x^2 ∈ Complex.slitPlane)
    (hW : r < 0 → e+f*x^2 ≠ 0) (hinj : Function.Injective ![(0 : ℂ), -a/b, -c/d, -e/f]) :
    let ρ : Fin 4 → ℂ := ![0, -a/b, -c/d, -e/f]
    let E : Fin 4 → ℤ := ![j,p+1,q+1,r]
    let T := Finset.univ.filter fun i => (-(E i)).toNat ≠ 0
    let u := cubicLegendreCoordinate 0 (ρ 1) (x^2)
    let k := ρ 1/ρ 2
    let Y (t : ℂ) := x*ComplexFunctions.sqrt (t/x^2)*
      (ComplexFunctions.sqrt (a+b*t)*ComplexFunctions.sqrt (c+d*t))
    1-u ∈ Complex.slitPlane → 1-k*u ∈ Complex.slitPlane →
    (r < 0 → 1-x^2/ρ 3 ∈ Complex.slitPlane) →
    ∃ (D : ℂ → ℂ) (c₀ c₁ : ℂ) (R : Fin 4 → ℂ), RationalGerm u D ∧
      HasDerivAt (fun t => (2 : ℂ)⁻¹*
        complexSplitCubicPrimitive T ρ R 0 (ρ 1) (ρ 2) (b*d) (x^2) Y D c₀ c₁ (t^2))
        (x^(2*j)*(a+b*x^2)^((1/2 : ℂ)+(p : ℂ))*
          (c+d*x^2)^((1/2 : ℂ)+(q : ℂ))*(e+f*x^2)^r) x := by
  classical
  intro ρ E T u k Y hu1 huk hp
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
  have hSq : (fun t => Y t^2) =ᶠ[𝓝 (x^2)] fun t => (b*d)*((t-0)*(t-ρ 1)*(t-ρ 2)) := by
    apply Filter.Eventually.of_forall
    intro t
    have he : x^2*(t/x^2) = t := by field_simp [hx₂]
    change (x*ComplexFunctions.sqrt (t/x^2)*y t)^2 = _
    simp only [y,mul_pow,OSR.SymbolicDerivative.FnC.sqrt_sq,he,hUf,hVf,sub_zero]
    ring
  let n (i : Fin 4) := (-(E i)).toNat
  have hreg (i : Fin 4) : i ∈ T → x^2 ≠ ρ i := by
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
      have hn := (Finset.mem_filter.mp ht).2
      change (-r).toNat ≠ 0 at hn
      exact hW (by omega) (show W (x^2) = 0 by rw [hWf,he,sub_self,mul_zero])
  have h₁ : (0 : ℂ) ≠ ρ 1 := hinj.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h₂ : (0 : ℂ) ≠ ρ 2 := hinj.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h₃ : (0 : ℂ) ≠ ρ 3 := hinj.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h₁₂ : ρ 1 ≠ ρ 2 := hinj.ne (by decide)
  let L := cubicLegendreCoordinate 0 (ρ 1)
  have hu : u ≠ 0 := by
    change (x^2-0)/(ρ 1-0) ≠ 0
    simpa only [sub_zero] using div_ne_zero hx₂ h₁.symm
  have hPi (i : Fin 4) : i ∈ T →
      L (ρ i)*(1-L (ρ i))*(1-k*L (ρ i)) ≠ 0 → 1-(L (ρ i))⁻¹*u ∈ Complex.slitPlane := by
    fin_cases i
    · intro _ hn
      exfalso
      apply hn
      change L 0*(1-L 0)*(1-k*L 0) = 0
      simp [L,cubicLegendreCoordinate]
    · intro _ hn
      exfalso
      apply hn
      change L (ρ 1)*(1-L (ρ 1))*(1-k*L (ρ 1)) = 0
      have he : L (ρ 1) = 1 := by simp [L,cubicLegendreCoordinate,h₁.symm]
      rw [he,sub_self,mul_zero,zero_mul]
    · intro _ hn
      exfalso
      apply hn
      change L (ρ 2)*(1-L (ρ 2))*(1-k*L (ρ 2)) = 0
      have he : k*L (ρ 2) = 1 := by
        change ρ 1/ρ 2*((ρ 2-0)/(ρ 1-0)) = 1
        simp only [sub_zero,div_mul_div_comm,mul_comm (ρ 1),div_self (mul_ne_zero h₂.symm h₁.symm)]
      rw [he,sub_self,mul_zero]
    · intro ht _
      have hn := (Finset.mem_filter.mp ht).2
      change (-r).toNat ≠ 0 at hn
      change 1-(L (ρ 3))⁻¹*u ∈ Complex.slitPlane
      have he : (L (ρ 3))⁻¹*u = x^2/ρ 3 := by
        change ((ρ 3-0)/(ρ 1-0))⁻¹*((x^2-0)/(ρ 1-0)) = _
        simp only [sub_zero,inv_div]
        field_simp [h₁.symm,h₃.symm]
      rw [he]
      exact hp (by omega)
  let g := b^(p+1)*d^(q+1)*f^r
  let N : Polynomial ℂ := Polynomial.C g * ∏ i : Fin 4, (Polynomial.X-Polynomial.C (ρ i))^(E i).toNat
  have hr : N.eval (x^2)/(∏ i ∈ T, (x^2-ρ i)^n i) =
      (x^2)^j*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r) := by
    have he : (∏ i ∈ T, (x^2-ρ i)^n i) = ∏ i, (x^2-ρ i)^n i := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : n i = 0 <;> simp [h,n] at *
    rw [he, split_zpow_polynomial ρ E g (x^2),Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change g*((x^2-0)^j*((x^2-ρ 1)^(p+1)*((x^2-ρ 2)^(q+1)*(x^2-ρ 3)^r))) = _
    rw [hUf,hVf,hWf]
    simp only [mul_zpow,sub_zero,g]
    ring
  have chart := complex_split_cubic_hermite_primitive (s := T) (ρ := ρ)
    h₁ h₂ h₁₂ (mul_ne_zero hb hd) hYd hSq hinj.injOn hreg n N
  simp only [sub_zero] at chart
  obtain ⟨D,c₀,c₁,R,hD,hF⟩ := chart hu hu1 huk hPi
  rw [hr,hY] at hF
  refine ⟨D,c₀,c₁,R,hD,(square_pullback_even j hx hy hF).congr_deriv ?_⟩
  rw [complex_binomial_half_order (Complex.slitPlane_ne_zero hU) p,
    complex_binomial_half_order (Complex.slitPlane_ne_zero hV) q]
  change x^(2*j)*(U (x^2)^(p+1)*V (x^2)^(q+1)*W (x^2)^r)/y (x^2) = _
  simp only [div_eq_mul_inv,mul_inv,y,U,V,W]
  ring

end OSR.RubiExtension.Toolkit
