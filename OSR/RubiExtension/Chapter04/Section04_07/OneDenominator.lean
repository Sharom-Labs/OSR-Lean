module

public import OSR.RubiExtension.Chapter04.Section04_07.DenominatorPairs
public import OSR.RubiExtension.Chapter04.Section04_07.OneAngleIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add -- shake: keep (derivative method notation)
import Mathlib.Analysis.Calculus.Deriv.Comp -- shake: keep (derivative method notation)
import Mathlib.Analysis.Calculus.Deriv.Mul -- shake: keep (derivative method notation)
import OSR.RubiExtension.Chapter04.Section04_07.NumeratorExpansion

@[expose] public section

/-! # Finish when only one affine angle carries poles -/

namespace OSR.RubiExtension

open Filter Topology Finset

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem LocalPrimitive.affine {f : K → K} {a b x : K} (h : LocalPrimitive f (a+b*x)) (hb : b ≠ 0) :
    LocalPrimitive (fun y => f (a+b*y)) x := by
  obtain ⟨F, hF⟩ := h
  have lin (y : K) : HasDerivAt (fun z => a+b*z) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).const_add a
  refine ⟨fun y => b⁻¹ * F (a+b*y), ((lin x).continuousAt.eventually hF).mono fun y hy => ?_⟩
  convert (hy.comp y (lin y)).const_mul b⁻¹ using 1
  · rfl
  · rw [mul_left_comm, inv_mul_cancel₀ hb, mul_one]

/-- A4 followed by A5, with no domain loss at zeros of nonnegative numerator powers. -/
theorem AngleCalculus.integrate_numerator {P : AnglePair K} (A : AngleCalculus P)
    (a b c x : K) (hb : b ≠ 0) (p q : ℕ) (m n : ℤ)
    (hm : PowerRegular (P.S (c+b*x)) m) (hn : PowerRegular (P.C (c+b*x)) n) :
    LocalPrimitive (fun y => P.S (a+b*y)^p * P.C (a+b*y)^q * P.pairedPower m n (c+b*y)) x := by
  let δ := a-c
  let z (y : K) := c+b*y
  let term (i j : ℕ) (y : K) :=
    ((p.choose i : K) * (q.choose j : K) * P.S δ ^ i * P.C δ ^ (p-i) *
      P.C δ ^ j * (-P.k * P.S δ) ^ (q-j)) *
      P.pairedPower (m + ((p-i + (q-j) : ℕ) : ℤ)) (n + ((i+j : ℕ) : ℤ)) (z y)
  have hp : LocalPrimitive (fun y => ∑ i ∈ range (p+1), ∑ j ∈ range (q+1), term i j y) x := by
    apply LocalPrimitive.sum
    intro i _
    apply LocalPrimitive.sum
    intro j _
    have hm' : PowerRegular (P.S (z x)) (m + ((p-i + (q-j) : ℕ) : ℤ)) := hm.imp_right (by omega)
    have hn' : PowerRegular (P.C (z x)) (n + ((i+j : ℕ) : ℤ)) := hn.imp_right (by omega)
    exact ((A.integrate _ _ (z x) hm' hn').affine hb).const_mul _
  have em : ∀ᶠ y in 𝓝 x, PowerRegular (P.S (z y)) m := by
    rcases hm with h | h
    · have hc : ContinuousAt (fun y => P.S (z y)) x :=
        (A.sinDeriv (z x)).continuousAt.comp (by dsimp [z]; fun_prop)
      exact (hc.eventually_ne h).mono fun _ h => .inl h
    · exact Eventually.of_forall fun _ => .inr h
  have en : ∀ᶠ y in 𝓝 x, PowerRegular (P.C (z y)) n := by
    rcases hn with h | h
    · have hc : ContinuousAt (fun y => P.C (z y)) x :=
        (A.cosDeriv (z x)).continuousAt.comp (by dsimp [z]; fun_prop)
      exact (hc.eventually_ne h).mono fun _ h => .inl h
    · exact Eventually.of_forall fun _ => .inr h
  refine hp.congr ((em.and en).mono fun y ⟨hy, hy'⟩ => ?_)
  have e := (P.expand_numerator δ (z y) p q m n hy hy').symm
  rwa [show δ+z y = a+b*y by dsimp [δ, z]; ring] at e

/-- The other basis, used for the nonnegative part of a normalized head. -/
def AngleBase.other : AngleBase → AngleBase
  | .sine => .cosine
  | .cosine => .sine

/-- A normalized factor with at most one denominator; its other order is a natural number. -/
def AnglePair.orderedPower (P : AnglePair K) (f : AngleBase) (m : ℤ) (p : ℕ) (z : K) : K :=
  P.base f z ^ m * P.base f.other z ^ p

/-- Either orientation of a numerator or denominator pair is taken by the same A4/A5 chain. -/
theorem AngleCalculus.integrate_ordered {P : AnglePair K} (A : AngleCalculus P)
    (f g : AngleBase) (a b c x : K) (hb : b ≠ 0) (j p q : ℕ) (n : ℤ)
    (hn : PowerRegular (P.base g (c+b*x)) n) :
    LocalPrimitive (fun y => P.orderedPower f (j : ℤ) p (a+b*y) * P.orderedPower g n q (c+b*y)) x := by
  cases f <;> cases g
  · simpa [AnglePair.orderedPower, AnglePair.pairedPower, AnglePair.base, AngleBase.other] using
      A.integrate_numerator a b c x hb j p n (q : ℤ) hn (Or.inr (Int.natCast_nonneg q))
  · simpa [AnglePair.orderedPower, AnglePair.pairedPower, AnglePair.base, AngleBase.other, mul_comm] using
      A.integrate_numerator a b c x hb j p (q : ℤ) n (Or.inr (Int.natCast_nonneg q)) hn
  · simpa [AnglePair.orderedPower, AnglePair.pairedPower, AnglePair.base, AngleBase.other, mul_comm] using
      A.integrate_numerator a b c x hb p j n (q : ℤ) hn (Or.inr (Int.natCast_nonneg q))
  · simpa [AnglePair.orderedPower, AnglePair.pairedPower, AnglePair.base, AngleBase.other, mul_comm] using
      A.integrate_numerator a b c x hb p j (q : ℤ) n (Or.inr (Int.natCast_nonneg q)) hn

end OSR.RubiExtension
