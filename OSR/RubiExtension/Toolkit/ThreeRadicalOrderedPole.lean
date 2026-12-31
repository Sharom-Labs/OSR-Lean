module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.RubiExtension.Toolkit.RealBinomialNormalization

@[expose] public section

namespace OSR.RubiExtension.Toolkit

open OSR.Heads Filter Topology
open scoped BigOperators

/-- The three Legendre kinds in the ordered exterior chart. The first-kind
formula does not require a nonzero slope of the denominator radical. -/
theorem real_three_radical_ordered_chart {a b c d e f x : ℝ}
    (he : e < 0) (hD : 0 < a*f-b*e) (hT : 0 < b*c-a*d)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let D := a*f-b*e
    let T := b*c-a*d
    let G := c*f-d*e
    let L := T/G
    let k := a/(e*L)
    let n := b/(f*L)
    let w (t : ℝ) := Real.sqrt L*Real.sqrt (e+f*t^2)/Real.sqrt (a+b*t^2)
    0 < G ∧ 0 < L ∧ 0 < f ∧ x ≠ 0 ∧ -1 < w x ∧ w x < 1 ∧
      RealEllipticPiDomain n (Real.arcsin (w x)) k ∧
      HasDerivAt (fun t => (t/Real.sqrt (t^2))*realEllipticF (Real.arcsin (w t)) k /
        Real.sqrt ((-e)*T))
        (Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))⁻¹ x ∧
      HasDerivAt (fun t => (t/Real.sqrt (t^2))*realEllipticE (Real.arcsin (w t)) k /
        ((D/(-e))*Real.sqrt ((-e)*T)))
        (x^2/(a+b*x^2)/(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))) x ∧
      (b ≠ 0 → HasDerivAt (fun t => (t/Real.sqrt (t^2))*
        ((D/f)*realEllipticPi n (Real.arcsin (w t)) k - a*realEllipticF (Real.arcsin (w t)) k)/
          (b*Real.sqrt ((-e)*T)))
        (x^2/(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))) x) := by
  intro D T G L k n w
  let U := a+b*x^2
  let V := c+d*x^2
  let W := e+f*x^2
  let s := Real.sqrt
  let Y := s U*s V*s W
  let S := s ((-e)*T)
  change 0 < U at hU
  change 0 < V at hV
  change 0 < W at hW
  change 0 < D at hD
  have he' := neg_pos.mpr he
  have hx : x ≠ 0 := by intro h; have this : 0 < e+f*x^2 := hW; rw [h] at this; simp at this; linarith
  have hx₂ := sq_pos_of_ne_zero hx
  have hf : 0 < f := pos_of_mul_pos_left (show 0 < f*x^2 by dsimp [W] at hW; linarith) hx₂.le
  have eqG : G*U-T*W = D*V := by dsimp [G,U,T,W,D,V]; ring
  have hG : 0 < G := pos_of_mul_pos_left (show 0 < G*U by
    rw [show G*U = T*W+D*V by linarith only [eqG]]
    exact add_pos (mul_pos hT hW) (mul_pos hD hV)) hU.le
  have hL : 0 < L := div_pos hT hG
  have ns (z : ℝ) (hz : 0 < z) : s z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have nd : s (D/G) ≠ 0 := ns _ (div_pos hD hG)
  have ne : s (D/(-e)) ≠ 0 := ns _ (div_pos hD he')
  have nS : S ≠ 0 := ns _ (mul_pos he' hT)
  have nax : |x| ≠ 0 := abs_ne_zero.mpr hx
  have nY : Y ≠ 0 := mul_ne_zero (mul_ne_zero (ns _ hU) (ns _ hV)) (ns _ hW)
  have eU : s U^2 = U := Real.sq_sqrt hU.le
  have eW : s W^2 = W := Real.sq_sqrt hW.le
  have eu : w x^2 = L*W/U := by
    dsimp only [w]; rw [div_pow,mul_pow,Real.sq_sqrt hL.le,eW,eU]
  have h₁ : 1-w x^2 = (D/G)*(V/U) := by
    rw [eu]
    calc
      _ = (G*U-T*W)/(G*U) := by dsimp only [L]; field_simp [hG.ne',hU.ne']
      _ = _ := by rw [eqG]; field_simp [hG.ne',hU.ne']
  have h₂ : 1-k*w x^2 = (D/(-e))*(x^2/U) := by
    rw [eu]
    calc
      _ = (e*U-a*W)/(e*U) := by dsimp only [k]; field_simp [hL.ne',he.ne,hU.ne']
      _ = _ := by
        rw [show e*U-a*W = -D*x^2 by dsimp [U,W,D]; ring]
        field_simp [he.ne,hU.ne']
  have h₃ : 1-n*w x^2 = D/(f*U) := by
    rw [eu]
    calc
      _ = (f*U-b*W)/(f*U) := by dsimp only [n]; field_simp [hL.ne',hf.ne',hU.ne']
      _ = _ := by rw [show f*U-b*W = D by dsimp [U,W,D]; ring]
  have hw : -1 < w x ∧ w x < 1 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp
    (sub_pos.mp (h₁ ▸ mul_pos (div_pos hD hG) (div_pos hV hU))))
  have hs := Real.sin_arcsin hw.1.le hw.2.le
  have hleft := Real.neg_pi_div_two_lt_arcsin.mpr hw.1
  have hright := Real.arcsin_lt_pi_div_two.mpr hw.2
  have hdom : RealEllipticPiDomain n (Real.arcsin (w x)) k := by
    refine ⟨realEllipticDomain_of_abs_le hleft.le hright.le (by
      rw [hs,h₂]; exact mul_pos (div_pos hD he') (div_pos hx₂ hU)), ?_,fun _ => abs_lt.mpr ⟨hleft,hright⟩⟩
    rw [hs,h₃]; exact (div_pos hD (mul_pos hf hU)).ne'
  have line (A B : ℝ) : HasDerivAt (fun t : ℝ => A+B*t^2) (2*B*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul B).const_add A using 1
    · rfl
    · simp [id_eq]; ring
  have dw : HasDerivAt w (s L*D*x/(s W*(s U)^3)) x := by
    refine (((((Real.hasDerivAt_sqrt hW.ne').comp x (line e f)).const_mul (s L)).fun_div
      ((Real.hasDerivAt_sqrt hU.ne').comp x (line a b)) (ns _ hU))).congr_deriv ?_
    change (s L*(1/(2*s W)*(2*f*x))*s U-(s L*s W)*(1/(2*s U)*(2*b*x)))/(s U)^2 = _
    field_simp [ns _ hU,ns _ hW]
    rw [eU,eW]
    dsimp [U,W,D]
    ring
  have dφ := (Real.hasDerivAt_arcsin hw.1.ne' hw.2.ne).comp x dw
  have r1 : s (1-w x^2) = s (D/G)*s V/s U := by
    rw [h₁]
    dsimp only [s]
    rw [Real.sqrt_mul (div_nonneg hD.le hG.le),Real.sqrt_div hV.le,mul_div_assoc]
  have r2 : s (1-k*w x^2) = s (D/(-e))*|x|/s U := by
    rw [h₂]
    dsimp only [s]
    rw [Real.sqrt_mul (div_nonneg hD.le he'.le),Real.sqrt_div hx₂.le,Real.sqrt_sq_eq_abs,mul_div_assoc]
  have hS : S*s (D/G)*s (D/(-e)) = s L*D := by
    apply (sq_eq_sq₀ (by dsimp [s,S]; positivity) (by dsimp [s]; positivity)).mp
    change (s ((-e)*T)*s (D/G)*s (D/(-e)))^2 = (s L*D)^2
    dsimp only [s]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (mul_pos he' hT).le,
      Real.sq_sqrt (div_pos hD hG).le,Real.sq_sqrt (div_pos hD he').le,Real.sq_sqrt hL.le]
    dsimp only [L]
    field_simp [hG.ne',he.ne]
    rfl
  let g := (S/Y)*(x/|x|)
  have deriv_eq : (s (1-k*w x^2))⁻¹*((1/s (1-w x^2))*(s L*D*x/(s W*(s U)^3))) = g := by
    rw [r1,r2,← hS]
    dsimp only [g,Y]
    generalize hA : s U = A at *
    generalize hB : s V = B at *
    generalize hC : s W = C at *
    generalize hP : s (D/G) = P at *
    generalize hQ : s (D/(-e)) = Q at *
    field_simp [hA ▸ ns _ hU,hB ▸ ns _ hV,hC ▸ ns _ hW,nd,ne,nax]
  have hF : HasDerivAt (fun t => realEllipticF (Real.arcsin (w t)) k) g x := by
    refine ((hasDerivAt_realEllipticF hdom.1).comp x dφ).congr_deriv ?_
    rw [hs]; exact deriv_eq
  let q := 1-k*w x^2
  have hq : 0 < q := by
    dsimp only [q]
    rw [h₂]
    exact mul_pos (div_pos hD he') (div_pos hx₂ hU)
  have hE : HasDerivAt (fun t => realEllipticE (Real.arcsin (w t)) k) (q*g) x := by
    refine ((hasDerivAt_realEllipticE (Real.arcsin (w x)) k).comp x dφ).congr_deriv ?_
    rw [hs]
    let y := 1/s (1-w x^2)*(s L*D*x/(s W*(s U)^3))
    change s q*y = q*g
    calc
      _ = (s q)^2*((s q)⁻¹*y) := by field_simp [ns _ hq]
      _ = _ := by rw [Real.sq_sqrt hq.le, deriv_eq]
  have hPi : HasDerivAt (fun t => realEllipticPi n (Real.arcsin (w t)) k) (g/(1-n*w x^2)) x := by
    refine ((hasDerivAt_realEllipticPi hdom).comp x dφ).congr_deriv ?_
    rw [hs,mul_inv,mul_assoc,deriv_eq]
    exact mul_comm _ _
  have hsign : ∀ᶠ t in 𝓝 x, t/s (t^2) = x/|x| := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · filter_upwards [gt_mem_nhds hn] with t ht
      simp [s,Real.sqrt_sq_eq_abs,abs_of_neg ht,abs_of_neg hn,ht.ne,hx,div_neg_eq_neg_div]
    · filter_upwards [lt_mem_nhds hp] with t ht
      simp [s,Real.sqrt_sq_eq_abs,abs_of_pos ht,abs_of_pos hp,ht.ne',hx]
  have hsign₂ : (x/|x|)^2 = 1 := by rw [div_pow,sq_abs,div_self hx₂.ne']
  refine ⟨hG,hL,hf,hx,hw.1,hw.2,hdom,?_,?_,?_⟩
  · refine (((hF.const_mul (x/|x|)).div_const S).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsign] with t ht
      dsimp only [s] at ht
      rw [ht]
    change (x/|x|)*g/S = Y⁻¹
    dsimp only [g]
    calc
      _ = (x/|x|)^2 * Y⁻¹ := by field_simp [nS,nY,nax]
      _ = _ := by rw [hsign₂,one_mul]
  · refine (((hE.const_mul (x/|x|)).div_const ((D/(-e))*S)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsign] with t ht
      dsimp only [s] at ht
      rw [ht]
    change (x/|x|)*(q*g)/((D/(-e))*S) = x^2/U/Y
    dsimp only [q, g]
    rw [h₂]
    calc
      _ = (x/|x|)^2*(x^2/U/Y) := by field_simp [nS,nY,nax,hD.ne',he.ne,hU.ne']
      _ = _ := by rw [hsign₂,one_mul]
  intro hb
  refine (((((hPi.const_mul (D/f)).fun_sub (hF.const_mul a)).const_mul (x/|x|)).div_const
    (b*S)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hsign] with t ht
    dsimp only [s] at ht
    rw [ht]
  change ((x/|x|)*((D/f)*(g/(1-n*w x^2))-a*g))/(b*S) = x^2/Y
  rw [h₃]
  calc
    _ = (x/|x|)^2*((U-a)/(b*Y)) := by
      dsimp only [g]
      rw [show (D/f)*(S/Y*(x/|x|)/(D/(f*U))) = U*(S/Y*(x/|x|)) by
        field_simp [hD.ne',hf.ne',hU.ne',nY,nax]]
      field_simp [hb,nS,nY,nax]
    _ = _ := by rw [hsign₂,one_mul,show U-a = b*x^2 by dsimp [U]; ring]; field_simp [hb,nY]

/-- Exterior third-kind moment using two ordered branch differences.
Unlike the chart anchored by a positive intercept, this one includes
three negative intercepts. The sign of the original variable is carried
outside the two elliptic terms. -/
theorem real_three_radical_ordered_pole {a b c d e f x : ℝ}
    (he : e < 0) (hb : b ≠ 0) (hD : 0 < a*f-b*e) (hT : 0 < b*c-a*d)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let D := a*f-b*e
    let T := b*c-a*d
    let G := c*f-d*e
    let L := T/G
    let k := a/(e*L)
    let n := b/(f*L)
    let w (t : ℝ) := Real.sqrt L*Real.sqrt (e+f*t^2)/Real.sqrt (a+b*t^2)
    0 < G ∧ 0 < L ∧ 0 < f ∧ x ≠ 0 ∧ -1 < w x ∧ w x < 1 ∧
      RealEllipticPiDomain n (Real.arcsin (w x)) k ∧
      HasDerivAt (fun t => (t/Real.sqrt (t^2))*
        ((D/f)*realEllipticPi n (Real.arcsin (w t)) k - a*realEllipticF (Real.arcsin (w t)) k)/
          (b*Real.sqrt ((-e)*T)))
        (x^2/(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))) x := by
  intro D T G L k n w
  obtain ⟨hG,hL,hf,hx,hlo,hhi,hdom,_,_,hd⟩ :=
    real_three_radical_ordered_chart he hD hT hU hV hW
  exact ⟨hG,hL,hf,hx,hlo,hhi,hdom,hd hb⟩

/-- Three distinct negative-intercept radicals always admit a binding of
the ordered moment rule on the regular real source domain. -/
theorem negative_intercepts_ordered_pole_binding (a b : Fin 3 → ℝ) {x : ℝ}
    (ha : ∀ i, a i < 0) (hpos : ∀ i, 0 < a i+b i*x^2)
    (hρ : Function.Injective (fun i => -a i/b i)) :
    ∃ i j k : Fin 3, -a j/b j < -a i/b i ∧ -a i/b i < -a k/b k ∧
      a k < 0 ∧ b i ≠ 0 ∧ 0 < a i*b k-b i*a k ∧ 0 < b i*a j-a i*b j := by
  let ρ (i : Fin 3) := -a i/b i
  obtain ⟨l,m,r,hlm,hmr,hsort⟩ := sorted_three_factors ρ hρ
  have root (t : ℝ) (ht : (t-l)*(t-m)*(t-r) = 0) : ∃ i, t = ρ i := by
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((hsort t).trans ht)
    exact ⟨i,sub_eq_zero.mp hi⟩
  obtain ⟨j,hj⟩ := root l (by simp)
  obtain ⟨i,hi⟩ := root m (by simp)
  obtain ⟨k,hk⟩ := root r (by simp)
  have ai (i : Fin 3) : 0 < b i :=
    pos_of_mul_pos_left (show 0 < b i*x^2 by linarith only [ha i,hpos i]) (sq_nonneg x)
  have hr (i : Fin 3) : a i = -b i*ρ i := by dsimp [ρ]; field_simp [(ai i).ne']
  have δ (p q : Fin 3) (h : ρ p < ρ q) : 0 < a p*b q-b p*a q := by
    rw [hr p,hr q,show (-b p*ρ p)*b q-b p*(-b q*ρ q) = b p*b q*(ρ q-ρ p) by ring]
    exact mul_pos (mul_pos (ai p) (ai q)) (sub_pos.mpr h)
  have hji : ρ j < ρ i := hj ▸ hi ▸ hlm
  have hik : ρ i < ρ k := hi ▸ hk ▸ hmr
  refine ⟨i,j,k,hji,hik,ha k,(ai i).ne',δ i k hik,?_⟩
  have h := δ j i hji
  rwa [mul_comm (a j),mul_comm (b j)] at h

/-- In any real sign pattern with a negative intercept, choose the largest
positive branch endpoint. The other two source bases are positive at that
endpoint. Their order can then be chosen to make the remaining determinant
positive, without requiring the slopes to have the same sign. -/
theorem exterior_ordered_chart_binding (a b : Fin 3 → ℝ) {x : ℝ}
    (ha : ∃ k, a k < 0) (hb : ∀ i, b i ≠ 0) (hpos : ∀ i, 0 < a i+b i*x^2)
    (hρ : Function.Injective (fun i => -a i/b i)) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a k < 0 ∧ 0 < a i*b k-b i*a k ∧ 0 < b i*a j-a i*b j := by
  classical
  let ρ (i : Fin 3) := -a i/b i
  let s : Finset (Fin 3) := Finset.univ.filter (fun k => a k < 0)
  have hs : s.Nonempty := by obtain ⟨k,hk⟩ := ha; exact ⟨k,by simp [s,hk]⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s ρ hs
  have hk' : a k < 0 := (Finset.mem_filter.mp hk).2
  have posSlope (i : Fin 3) (hi : a i < 0) : 0 < b i := pos_of_mul_pos_left
    (show 0 < b i*x^2 by linarith only [hi,hpos i]) (sq_nonneg x)
  have bk := posSlope k hk'
  have zero (i : Fin 3) : a i+b i*ρ i = 0 := by dsimp [ρ]; field_simp [hb i]; ring
  have rk : 0 < ρ k := div_pos (neg_pos.mpr hk') bk
  have rkx : ρ k < x^2 := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) bk.le
    linarith only [zero k,hpos k,hh]
  have endpoint (i : Fin 3) (hik : i ≠ k) : 0 < a i+b i*ρ k := by
    by_cases hi : a i < 0
    · have hle := hmax i (by simp [s,hi])
      have hlt : ρ i < ρ k := lt_of_le_of_ne hle (fun h => hik (hρ h))
      linarith only [zero i,mul_lt_mul_of_pos_left hlt (posSlope i hi)]
    · rcases lt_or_gt_of_ne (hb i) with h | h
      · linarith only [hpos i,mul_lt_mul_of_neg_left rkx h]
      · exact add_pos_of_nonneg_of_pos (le_of_not_gt hi) (mul_pos h rk)
  have δ (i : Fin 3) (hik : i ≠ k) : 0 < a i*b k-b i*a k := by
    have eq : b k*(a i+b i*ρ k) = a i*b k-b i*a k := by
      linear_combination (b i)*zero k
    rw [← eq]
    exact mul_pos bk (endpoint i hik)
  have others : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases k
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨i,j,hij,hik,hjk⟩ := others
  have nT : b i*a j-a i*b j ≠ 0 := by
    intro h
    apply hij (hρ ?_)
    field_simp [hb i,hb j]
    linarith only [h]
  rcases lt_or_gt_of_ne nT with h | h
  · exact ⟨j,i,k,hij.symm,hjk,hik,hk',δ j hjk,by linarith only [h]⟩
  · exact ⟨i,j,k,hij,hik,hjk,hk',δ i hik,h⟩

end OSR.RubiExtension.Toolkit
