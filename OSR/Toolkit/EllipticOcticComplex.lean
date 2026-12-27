module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.EllipticOctic
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- The two normalized octic weights have the same arcsine parameter. -/
theorem hasDerivAt_elliptic_octic_signed_complex {a k α β q s ε t : ℂ}
    (hα : α ≠ 0) (hm : β / α ≠ 1) (h₁ : α + β = 1) (h₂ : α * β = 1 / 8)
    (hq : q ≠ 0) (hq₂ : q ^ 2 = 4 * α) (hs : s ^ 2 = -ε) (hε : ε ^ 2 = 1)
    (ha : a ≠ 0) (hk : k ≠ 0)
    (hp : 1 - ε * (k * t) ^ 2 ≠ 0)
    (hU : 1 - (q * s * (k * t) / (1 - ε * (k * t) ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hV : 1 - β / α * (q * s * (k * t) / (1 - ε * (k * t) ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hf : a * (1 + (k * t) ^ 8) ∈ Complex.slitPlane) :
    let y := fun x : ℂ => k * x
    let P := fun x => 1 - ε * y x ^ 2
    let w := fun x => q * s * y x / P x
    let U := fun x => 1 - w x ^ 2
    let m := β / α
    let V := fun x => 1 - m * w x ^ 2
    let f := fun x => a * (1 + y x ^ 8)
    let G := fun x => P x ^ 2 * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) /
      (ComplexFunctions.sqrt (f x) * (q * s * k))
    ComplexEllipticFDomain (ComplexFunctions.arcsin (w t)) m ∧
      HasDerivAt (fun x => G x * complexEllipticF (ComplexFunctions.arcsin (w x)) m)
        ((1 + ε * y t ^ 2) / ComplexFunctions.sqrt (f t)) t := by
  dsimp only
  let y := fun x : ℂ => k * x
  let P := fun x => 1 - ε * y x ^ 2
  let w := fun x => q * s * y x / P x
  let U := fun x => 1 - w x ^ 2
  let m := β / α
  let V := fun x => 1 - m * w x ^ 2
  let f := fun x => a * (1 + y x ^ 8)
  let C := q * s * k
  let G := fun x => P x ^ 2 * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) /
      (ComplexFunctions.sqrt (f x) * C)
  change P t ≠ 0 at hp
  change U t ∈ Complex.slitPlane at hU
  change V t ∈ Complex.slitPlane at hV
  change f t ∈ Complex.slitPlane at hf
  have hs₀ : s ≠ 0 := by
    rintro rfl
    have he : ε = 0 := by simpa using hs.symm
    simp [he] at hε
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero hq hs₀) hk
  have dy : HasDerivAt y k t := by simpa [y] using (hasDerivAt_id' t).const_mul k
  have dP := ((dy.fun_pow 2).const_mul ε).const_sub 1
  have dW : HasDerivAt w (C * (1 + ε * y t ^ 2) / P t ^ 2) t := by
    refine ((dy.const_mul (q * s)).div dP hp).congr_deriv ?_
    dsimp only [P, C, y]; ring
  have da := (SymbolicDerivative.FnC.hasStrictDerivAt_arcsin hU).hasDerivAt.comp t dW
  have hSin : Complex.sin (ComplexFunctions.arcsin (w t)) = w t :=
    InverseFunctionValueLaws.complex.sin_arcsin (w t) hU
  have hFD : ComplexEllipticFDomain (ComplexFunctions.arcsin (w t)) m :=
    ⟨by rw [hSin]; exact hV, fun h => (hm h).elim⟩
  have du := ((dW.fun_pow 2).const_sub 1).differentiableAt
  have dv := (((dW.fun_pow 2).const_mul m).const_sub 1).differentiableAt
  have df := (((dy.fun_pow 8).const_add 1).const_mul a).differentiableAt
  have hz : ComplexFunctions.sqrt (f t) ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hf
  have dG : DifferentiableAt ℂ G t := (((dP.differentiableAt.fun_pow 2).fun_mul
      (complex_sqrt_differentiable hU du)).fun_mul (complex_sqrt_differentiable hV dv)).fun_div
      ((complex_sqrt_differentiable hf df).mul_const C) (mul_ne_zero hz hC)
  have hu := sqrt_ne_zero_of_mem_slitPlane hU
  have hv := sqrt_ne_zero_of_mem_slitPlane hV
  have g₀ : G t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) hu) hv) (mul_ne_zero hz hC)
  have hUV (x : ℂ) (hx : P x ≠ 0) : P x ^ 2 * U x * (P x ^ 2 * V x) = 1 + y x ^ 8 := by
    have hW : (P x) ^ 2 * (w x) ^ 2 = -4 * ε * α * y x ^ 2 := by
      dsimp only [w]; rw [div_pow, mul_pow, mul_pow, hq₂, hs]
      field_simp [hx]
    have hU' : P x ^ 2 * U x = P x ^ 2 + 4 * ε * α * y x ^ 2 := by
      dsimp only [U]; rw [mul_sub, hW]; ring
    have hV' : P x ^ 2 * V x = P x ^ 2 + 4 * ε * β * y x ^ 2 := by
      dsimp only [V, m]; rw [mul_sub, mul_left_comm, hW]; field_simp [hα]; ring
    rw [hU', hV']
    calc
      _ = P x ^ 4 + 4 * ε * (α + β) * y x ^ 2 * P x ^ 2 + 16 * ε ^ 2 * (α * β) * y x ^ 4 := by ring
      _ = _ := by
        rw [h₁, h₂, hε]; dsimp only [P]
        ring_nf; rw [hε, show ε ^ 4 = (ε ^ 2) ^ 2 by ring, hε]; ring
  have hl : ∀ᶠ x in 𝓝 t, G x ^ 2 = (a * C ^ 2)⁻¹ := by
    filter_upwards [dP.continuousAt.eventually_ne hp, df.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hf)] with x hp' hf'
    have h1 : 1 + y x ^ 8 ≠ 0 := right_ne_zero_of_mul (show a * (1 + y x ^ 8) ≠ 0 from hf')
    dsimp only [G, f]
    simp only [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq]
    have hprod : (P x ^ 2) ^ 2 * U x * V x = 1 + y x ^ 8 := by linear_combination hUV x hp'
    rw [hprod]
    field_simp [ha, hC, h1]
  have dF := hasDerivAt_mul_of_sq_eventually_const dG hl g₀ ((hasDerivAt_complexEllipticF hFD).comp t da)
  refine ⟨hFD, dF.congr_deriv ?_⟩
  rw [hSin, one_div]
  change (P t ^ 2 * ComplexFunctions.sqrt (U t) * ComplexFunctions.sqrt (V t) /
      (ComplexFunctions.sqrt (f t) * C)) * ((ComplexFunctions.sqrt (V t))⁻¹ *
        ((ComplexFunctions.sqrt (U t))⁻¹ * (C * (1 + ε * y t ^ 2) / P t ^ 2))) =
      (1 + ε * y t ^ 2) / ComplexFunctions.sqrt (f t)
  field_simp [hz, hC, hu, hv, hp]

private theorem positive_affine_mem_slitPlane {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (a : ℂ) + (b : ℂ) * z ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · exact Or.inl (by simpa [Complex.add_re, Complex.mul_re] using add_pos ha (mul_pos hb h))
  · exact Or.inr (by simpa [Complex.add_im, Complex.mul_im] using mul_ne_zero hb.ne' h)

/-- The single quotient cut gives both arcsine radicands for either sign. -/
theorem octic_complex_cuts {ε s y : ℂ} (hs : s ^ 2 = -ε)
    (hZ : (1 + ε * y ^ 2) ^ 2 / (1 - ε * y ^ 2) ^ 2 ∈ Complex.slitPlane) :
    let α : ℂ := octicAlpha
    let β : ℂ := octicBeta
    let q := 2 * ComplexFunctions.sqrt α
    let P := 1 - ε * y ^ 2
    let w := q * s * y / P
    P ≠ 0 ∧ 1 - w ^ 2 ∈ Complex.slitPlane ∧ 1 - β / α * w ^ 2 ∈ Complex.slitPlane := by
  dsimp only
  let α : ℂ := octicAlpha
  let β : ℂ := octicBeta
  let q := 2 * ComplexFunctions.sqrt α
  let P := 1 - ε * y ^ 2
  let Z := (1 + ε * y ^ 2) ^ 2 / P ^ 2
  let w := q * s * y / P
  obtain ⟨hb, hba, _, h₁, _⟩ := octic_parameters
  have ha := hb.trans hba
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsum : α + β = 1 := by dsimp only [α, β]; exact_mod_cast h₁
  have hq : q ^ 2 = 4 * α := by dsimp only [q]; rw [mul_pow, SymbolicDerivative.FnC.sqrt_sq]; norm_num
  have hp : P ≠ 0 := fun h => Complex.slitPlane_ne_zero hZ (by change _ / P ^ 2 = _; simp [h])
  have hW : w ^ 2 = -(4 * α * ε * y ^ 2) / P ^ 2 := by dsimp only [w]; rw [div_pow, mul_pow, mul_pow, hq, hs]; ring
  have hA : 1 - w ^ 2 = β + α * Z := by
    rw [hW]; dsimp only [Z]; field_simp [hp]; dsimp only [P]
    rw [show β = 1 - α by linear_combination hsum]; ring
  have hB : 1 - β / α * w ^ 2 = α + β * Z := by
    rw [hW]; dsimp only [Z]; field_simp [hp, hα]; dsimp only [P]
    rw [show β = 1 - α by linear_combination hsum]; ring
  refine ⟨hp, ?_, ?_⟩
  · change 1 - w ^ 2 ∈ Complex.slitPlane
    rw [hA]; exact positive_affine_mem_slitPlane hb ha hZ
  · change 1 - β / α * w ^ 2 ∈ Complex.slitPlane
    rw [hB]; exact positive_affine_mem_slitPlane ha hb hZ

/-- The normalized cut and its reciprocal describe the two signed charts. -/
theorem octic_complex_signed_cuts {k t : ℂ}
    (h : (1 - (k * t) ^ 2) ^ 2 / (1 + (k * t) ^ 2) ^ 2 ∈ Complex.slitPlane) :
    let α : ℂ := octicAlpha
    let β : ℂ := octicBeta
    let q := 2 * ComplexFunctions.sqrt α
    ∀ ε s : ℂ, (ε = 1 ∨ ε = -1) → s ^ 2 = -ε →
    let P := 1 - ε * (k * t) ^ 2
    let w := q * s * (k * t) / P
    P ≠ 0 ∧ 1 - w ^ 2 ∈ Complex.slitPlane ∧ 1 - β / α * w ^ 2 ∈ Complex.slitPlane := by
  dsimp only
  intro ε s he hs
  apply octic_complex_cuts hs
  rcases he with rfl | rfl
  · simpa only [one_mul, inv_div] using slitPlane_inv h
  · simpa only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add] using h

/-- The rational quotient is nonconstant near all points, even its isolated poles. -/
theorem octic_cut_has_nonzero_derivative_near {k : ℂ} (hk : k ≠ 0) (t : ℂ) :
    let P := fun x : ℂ => 1 + (k * x) ^ 2
    let M := fun x : ℂ => 1 - (k * x) ^ 2
    ∀ᶠ x in 𝓝[≠] t, P x ≠ 0 ∧ HasNonzeroDerivativeNear x (fun z => M z ^ 2 / P z ^ 2) := by
  dsimp only
  let P := fun x : ℂ => 1 + (k * x) ^ 2
  let M := fun x : ℂ => 1 - (k * x) ^ 2
  have dY (z : ℂ) : HasDerivAt (fun x => (k * x) ^ 2) (2 * k ^ 2 * z) z := by
    refine (((hasDerivAt_id' z).const_mul k).fun_pow 2).congr_deriv ?_
    simp; ring
  have ht0 : ∀ᶠ x : ℂ in 𝓝[≠] t, x ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt (hasDerivAt_id' t) (fun _ => one_ne_zero)
  have htP : ∀ᶠ x in 𝓝[≠] t, P x ≠ 0 := by
    refine eventually_ne_zero_of_hasDerivAt ((dY t).const_add 1) fun h => ?_
    have ht : t ≠ 0 := fun hz => by simp [hz, P, M] at h
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hk)) ht
  have htM : ∀ᶠ x in 𝓝[≠] t, M x ≠ 0 := by
    refine eventually_ne_zero_of_hasDerivAt ((dY t).const_sub 1) fun h => ?_
    have ht : t ≠ 0 := fun hz => by simp [hz, P, M] at h
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hk)) ht)
  filter_upwards [ht0, htP, htM] with x hx hxP hxM
  refine ⟨hxP, ⟨fun z => -(8 * k ^ 2 * z * M z) / P z ^ 3, ?_⟩⟩
  have h₀ := continuous_id.continuousAt.eventually_ne hx
  have hP := ((dY x).const_add 1).continuousAt.eventually_ne hxP
  have hM := ((dY x).const_sub 1).continuousAt.eventually_ne hxM
  filter_upwards [nhdsWithin_le_nhds (h₀.and (hP.and hM))] with z hz
  refine ⟨((((dY z).const_sub 1).fun_pow 2).div (((dY z).const_add 1).fun_pow 2)
    (pow_ne_zero _ hz.2.1)).congr_deriv ?_, ?_⟩
  · change ((2 * M z ^ 1 * -(2 * k ^ 2 * z)) * P z ^ 2 -
      M z ^ 2 * (2 * P z ^ 1 * (2 * k ^ 2 * z))) / (P z ^ 2) ^ 2 = _
    field_simp [hz.2.1]; dsimp only [P, M]; ring
  · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ hk)) hz.1) hz.2.2)) (pow_ne_zero _ hz.2.1)

/-- The complex octic weight splits into the two signed charts on a single slit. -/
theorem hasDerivAt_elliptic_octic_weighted_complex {a k c d t : ℂ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hR : (1 - (k * t) ^ 2) ^ 2 / (1 + (k * t) ^ 2) ^ 2 ∈ Complex.slitPlane)
    (hf : a * (1 + (k * t) ^ 8) ∈ Complex.slitPlane) :
    let α : ℂ := octicAlpha
    let β : ℂ := octicBeta
    let q := 2 * ComplexFunctions.sqrt α
    let m := β / α
    let P := fun ε (x : ℂ) => 1 - ε * (k * x) ^ 2
    let w := fun ε s x => q * s * (k * x) / P ε x
    let U := fun ε s x => 1 - w ε s x ^ 2
    let V := fun ε s x => 1 - m * w ε s x ^ 2
    let f := fun x => a * (1 + (k * x) ^ 8)
    let G := fun ε s x => P ε x ^ 2 * ComplexFunctions.sqrt (U ε s x) * ComplexFunctions.sqrt (V ε s x) /
      (ComplexFunctions.sqrt (f x) * (q * s * k))
    let L := fun ε s x => G ε s x * complexEllipticF (ComplexFunctions.arcsin (w ε s x)) m
    (∀ ε s, (ε = 1 ∨ ε = -1) → s ^ 2 = -ε → ComplexEllipticFDomain (ComplexFunctions.arcsin (w ε s t)) m) ∧
    HasDerivAt (fun x => 2⁻¹ * ((c + d / k ^ 2) * L 1 Complex.I x + (c - d / k ^ 2) * L (-1) 1 x))
      ((c + d * t ^ 2) / ComplexFunctions.sqrt (f t)) t := by
  dsimp only
  obtain ⟨hβ, hβα, _, h₁, h₂⟩ := octic_parameters
  let α : ℂ := octicAlpha
  let β : ℂ := octicBeta
  let q := 2 * ComplexFunctions.sqrt α
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ.trans hβα).ne'
  have hm : β / α ≠ 1 := by
    dsimp only [β, α]
    rw [← Complex.ofReal_div, ← Complex.ofReal_one]
    exact fun h => ((div_lt_one (hβ.trans hβα)).2 hβα).ne (Complex.ofReal_injective h)
  have h₁' : α + β = 1 := by dsimp only [α, β]; exact_mod_cast h₁
  have h₂' : α * β = 1 / 8 := by
    dsimp only [α, β]
    rw [← Complex.ofReal_mul, h₂]; norm_num
  have hq : q ≠ 0 := mul_ne_zero two_ne_zero (fun he => hα ((complex_sqrt_eq_zero α).1 he))
  have hq₂ : q ^ 2 = 4 * α := by dsimp only [q]; rw [mul_pow, SymbolicDerivative.FnC.sqrt_sq]; norm_num
  have key (ε s : ℂ) (he : ε = 1 ∨ ε = -1) (hs : s ^ 2 = -ε) := by
    obtain ⟨hP, hU, hV⟩ := octic_complex_signed_cuts hR ε s he hs
    have hε : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    exact hasDerivAt_elliptic_octic_signed_complex hα hm h₁' h₂' hq hq₂ hs hε ha hk hP hU hV hf
  have d₁ := (key 1 Complex.I (.inl rfl) Complex.I_sq).2.const_mul (c + d / k ^ 2)
  have d₂ := (key (-1) 1 (.inr rfl) (by norm_num)).2.const_mul (c - d / k ^ 2)
  refine ⟨fun ε s he hs => (key ε s he hs).1, ((d₁.add d₂).const_mul (2 : ℂ)⁻¹).congr_deriv ?_⟩
  let f := ComplexFunctions.sqrt (a * (1 + (k * t) ^ 8))
  have hnf : f ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hf
  change 2⁻¹ * ((c + d / k ^ 2) * ((1 + 1 * (k * t) ^ 2) / f) +
    (c - d / k ^ 2) * ((1 + -1 * (k * t) ^ 2) / f)) = (c + d * t ^ 2) / f
  field_simp [hk, hnf]; ring

end OSR.Toolkit
