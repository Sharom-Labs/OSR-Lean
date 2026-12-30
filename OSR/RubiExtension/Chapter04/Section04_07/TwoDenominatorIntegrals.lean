module

public import OSR.RubiExtension.Chapter04.Section04_07.OneDenominator
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A2/A3 remove the second denominator before the one-angle dispatch -/

namespace OSR.RubiExtension

open Filter Topology Finset

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {P : AnglePair K}

omit [CharZero K] in
private theorem affine_base_near (A : AngleCalculus P) (f : AngleBase) (a b x : K)
    (h : P.base f (a+b*x) ≠ 0) : ∀ᶠ y in 𝓝 x, P.base f (a+b*y) ≠ 0 := by
  have hd : Continuous (P.base f) := by
    cases f
    · exact continuous_iff_continuousAt.mpr fun y => (A.sinDeriv y).continuousAt
    · exact continuous_iff_continuousAt.mpr fun y => (A.cosDeriv y).continuousAt
  exact (hd.continuousAt.comp (by fun_prop : ContinuousAt (fun y => a+b*y) x)).eventually_ne h

private theorem oneDenominator (A : AngleCalculus P) (f g : AngleBase) (a b c x : K) (hb : b ≠ 0)
    (m n : ℤ) (p q : ℕ) (hm : PowerRegular (P.base f (a+b*x)) m)
    (hn : PowerRegular (P.base g (c+b*x)) n) (h : 0 ≤ m ∨ 0 ≤ n) :
    LocalPrimitive (fun y => P.orderedPower f m p (a+b*y) * P.orderedPower g n q (c+b*y)) x := by
  rcases h with h | h
  · lift m to ℕ using h
    exact A.integrateOrdered f g a b c x hb m p q n hn
  · lift n to ℕ using h
    exact (A.integrateOrdered g f c b a x hb n q p m hm).congr
      (Eventually.of_forall fun _ => mul_comm _ _)

/-- The zero-determinant chart uses a nonzero constant and the combined order.
The old denominator's poles remain excluded by the hypotheses. -/
theorem AngleCalculus.integrateProportional {P : AnglePair K} (A : AngleCalculus P)
    (f g : AngleBase) (a b c x : K) (hb : b ≠ 0) (m n : ℤ) (p q : ℕ)
    (hV : P.base g (c+b*x) ≠ 0) (hD : P.determinant f g (a-c) = 0) :
    LocalPrimitive (fun y => P.orderedPower f m p (a+b*y) * P.orderedPower g n q (c+b*y)) x := by
  obtain ⟨k, -, hk⟩ := P.proportionalBases f g (a-c) hD
  have h := (A.integrateOrdered f.other g a b c x hb p 0 q (m+n) (.inl hV)).const_mul (k^m)
  refine h.congr ((affine_base_near A g c b x hV).mono fun y hy => ?_)
  have e : P.base f (a+b*y) = k * P.base g (c+b*y) := by
    simpa only [show a-c+(c+b*y) = a+b*y by ring] using hk (c+b*y)
  simp only [AnglePair.orderedPower, pow_zero, mul_one, zpow_natCast, e, mul_zpow, zpow_add₀ hy]
  ring

private def leftScale (P : AnglePair K) (f g : AngleBase) : K :=
  match f, g with
  | .cosine, .cosine => -1
  | .sine, .cosine => P.k
  | _, _ => 1

private def rightScale (P : AnglePair K) (f g : AngleBase) : K :=
  match f, g with
  | .sine, .sine => -1
  | .cosine, .sine => P.k
  | _, _ => 1

omit [CharZero K] in
private theorem left_coeff (f g : AngleBase) (u v : K) :
    (P.bezoutCoefficients f g u v).1 = leftScale P f g * P.base g.other v := by
  cases f <;> cases g <;> simp [AnglePair.bezoutCoefficients, AnglePair.base, AngleBase.other, leftScale]

omit [CharZero K] in
private theorem right_coeff (f g : AngleBase) (u v : K) :
    (P.bezoutCoefficients f g u v).2 = rightScale P f g * P.base f.other u := by
  cases f <;> cases g <;> simp [AnglePair.bezoutCoefficients, AnglePair.base, AngleBase.other, rightScale]

/-- The nonzero-determinant chart introduces a closed sum of `r+s` terms,
each in the one-denominator class. It does not recurse on two denominators. -/
theorem AngleCalculus.integrateSplit {P : AnglePair K} (A : AngleCalculus P)
    (f g : AngleBase) (a b c x : K) (hb : b ≠ 0) (p q r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hU : P.base f (a+b*x) ≠ 0) (hV : P.base g (c+b*x) ≠ 0) (hD : P.determinant f g (a-c) ≠ 0) :
    LocalPrimitive (fun y => P.orderedPower f (-(r : ℤ)) p (a+b*y) *
      P.orderedPower g (-(s : ℤ)) q (c+b*y)) x := by
  let N := r+s-1
  let D := P.determinant f g (a-c)
  let term (i : ℕ) (y : K) := (N.choose i : K) * (leftScale P f g / D)^i * (rightScale P f g / D)^(N-i) *
    (P.orderedPower f ((i : ℤ)-r) (p+(N-i)) (a+b*y) * P.orderedPower g ((N : ℤ)-i-s) (q+i) (c+b*y))
  have hp : LocalPrimitive (fun y => ∑ i ∈ range (N+1), term i y) x := by
    apply LocalPrimitive.sum
    intro i _
    have horder : 0 ≤ (i : ℤ)-r ∨ 0 ≤ (N : ℤ)-i-s := by dsimp [N]; omega
    exact (oneDenominator A f g a b c x hb _ _ _ _ (.inl hU) (.inl hV) horder).const_mul _
  refine hp.congr ((affine_base_near A f a b x hU).and (affine_base_near A g c b x hV) |>.mono fun y ⟨hu, hv⟩ => ?_)
  let u := a+b*y
  let v := c+b*y
  have e : u-v = a-c := by dsimp [u, v]; ring
  have h := P.splitDenominators f g u v r s hr hs hu hv (by rwa [e])
  simp only [e, left_coeff, right_coeff] at h
  change _ = ∑ i ∈ range (N+1), _ at h
  dsimp only [AnglePair.orderedPower]
  let z := P.base f.other u ^ p * P.base g.other v ^ q
  calc
    _ = (∑ i ∈ range (N+1), (N.choose i : K) *
        ((leftScale P f g * P.base g.other v)/D)^ (i : ℤ) *
        ((rightScale P f g * P.base f.other u)/D)^ ((N : ℤ)-i) *
        P.base f u ^ ((i : ℤ)-r) * P.base g v ^ ((N : ℤ)-i-s)) * z := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hic : ((N-i : ℕ) : ℤ) = (N : ℤ)-i := by have := mem_range.mp hi; omega
      rw [← hic, zpow_natCast, zpow_natCast]
      simp only [term, AnglePair.orderedPower, pow_add, mul_div_right_comm, mul_pow, z, u, v, hic]
      ring
    _ = _ := by
      rw [← h]
      dsimp [z, u, v]
      ring

/-- Cover all ordered factors: dispatch one denominator first, then take the
proportional or the nonproportional chart when both orders are negative. -/
theorem AngleCalculus.integrateTwoOrdered {P : AnglePair K} (A : AngleCalculus P)
    (f g : AngleBase) (a b c x : K) (hb : b ≠ 0) (m n : ℤ) (p q : ℕ)
    (hm : PowerRegular (P.base f (a+b*x)) m) (hn : PowerRegular (P.base g (c+b*x)) n) :
    LocalPrimitive (fun y => P.orderedPower f m p (a+b*y) * P.orderedPower g n q (c+b*y)) x := by
  by_cases h : 0 ≤ m ∨ 0 ≤ n
  · exact oneDenominator A f g a b c x hb m n p q hm hn h
  have hnegm : m < 0 := lt_of_not_ge fun hz => h (.inl hz)
  have hnegn : n < 0 := lt_of_not_ge fun hz => h (.inr hz)
  have hU := hm.resolve_right (not_le.mpr hnegm)
  have hV := hn.resolve_right (not_le.mpr hnegn)
  by_cases hD : P.determinant f g (a-c) = 0
  · exact A.integrateProportional f g a b c x hb m n p q hV hD
  let r := (-m).toNat
  let s := (-n).toNat
  have er : -(r : ℤ) = m := by dsimp [r]; omega
  have es : -(s : ℤ) = n := by dsimp [s]; omega
  rw [← er, ← es]
  exact A.integrateSplit f g a b c x hb p q r s (by dsimp [r]; omega) (by dsimp [s]; omega) hU hV hD

end OSR.RubiExtension
