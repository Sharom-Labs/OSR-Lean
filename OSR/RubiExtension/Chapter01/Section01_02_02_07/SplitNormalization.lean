module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitFraction

@[expose] public section

/-! # Transport separated roots to the reciprocal chart -/
namespace OSR.RubiExtension.QuarticQuotients

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- The roots of `t` and of the two original quadratic factors remain
finite and separate when the original cubic is squarefree. -/
theorem reciprocal_split_normalization {c d e A B : K} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) (hDA : d+e*A ≠ 0) (hDB : d+e*B ≠ 0) :
    let r := 1/d
    let s := 1/(d+e*A)
    let t := 1/(d+e*B)
    let δ := c*(d+e*A)*(d+e*B)
    let q := (-d)*δ/e^3
    q ≠ 0 ∧ Function.Injective (splitPoles r s t) ∧
    (∀ u, 1-d*u = (-d)*(u-r)) ∧
    (∀ u, homogeneousQuadratic (c*A*B) (-c*(A+B)) c (1-d*u) (e*u) = δ*((u-s)*(u-t))) ∧
    (∀ u, cubic (c*A*B) (-c*(A+B)) c d e u = q*((u-r)*(u-s)*(u-t))) := by
  intro r s t δ q
  have hds : d ≠ d+e*A := by
    intro h
    exact (mul_ne_zero he hA) (by linear_combination -h)
  have hdt : d ≠ d+e*B := by
    intro h
    exact (mul_ne_zero he hB) (by linear_combination -h)
  have hst : d+e*A ≠ d+e*B := by
    intro h
    exact (mul_ne_zero he (sub_ne_zero.2 hAB)) (by linear_combination h)
  have hL (u : K) : 1-d*u = (-d)*(u-r) := by dsimp [r]; field_simp; ring
  have hQ (u : K) : homogeneousQuadratic (c*A*B) (-c*(A+B)) c (1-d*u) (e*u) = δ*((u-s)*(u-t)) := by
    have hs' : (d+e*A)*(u-s) = (d+e*A)*u-1 := by
      dsimp [s]
      rw [mul_sub, mul_one_div_cancel hDA]
    have ht' : (d+e*B)*(u-t) = (d+e*B)*u-1 := by
      dsimp [t]
      rw [mul_sub, mul_one_div_cancel hDB]
    calc
      _ = c * (((d+e*A)*u-1)*((d+e*B)*u-1)) := by unfold homogeneousQuadratic; ring
      _ = _ := by rw [← hs', ← ht']; dsimp [δ]; ring
  refine ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.2 hd) (mul_ne_zero (mul_ne_zero hc hDA) hDB))
    (pow_ne_zero _ he), split_poles_injective (one_div_ne_zero hd) (one_div_ne_zero hDA) (one_div_ne_zero hDB)
    (fun h => hds (inv_injective (by simpa only [r,s,t,one_div] using h))) (fun h => hdt (inv_injective (by simpa only [r,s,t,one_div] using h)))
    (fun h => hst (inv_injective (by simpa only [r,s,t,one_div] using h))), hL, hQ, ?_⟩
  intro u
  have H : cubic (c*A*B) (-c*(A+B)) c d e u =
      (1-d*u)*homogeneousQuadratic (c*A*B) (-c*(A+B)) c (1-d*u) (e*u) / e^3 := by
    unfold cubic homogeneousQuadratic
    ring
  rw [H]
  rw [hQ, hL]
  unfold q
  ring

end OSR.RubiExtension.QuarticQuotients
