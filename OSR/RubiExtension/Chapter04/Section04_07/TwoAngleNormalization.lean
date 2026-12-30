module

public import OSR.RubiExtension.Chapter04.Section04_07.DenominatorPairs
public import OSR.RubiExtension.Chapter04.Section04_07.PairedPowerRecurrences

@[expose] public section

/-! # Normalize the six circular or hyperbolic heads without canceling poles -/

namespace OSR.RubiExtension

/-- Sine, cosine, tangent, cotangent, secant, and cosecant. For the
hyperbolic addition pair these are the corresponding hyperbolic functions. -/
inductive AngleHead where
  | sin | cos | tan | cot | sec | csc
  deriving DecidableEq

variable {K : Type} [NontriviallyNormedField K]

/-- Each entry has the usual meaning with either circular or hyperbolic `S,C`. -/
def AnglePair.head (P : AnglePair K) : AngleHead → K → K
  | .sin => P.S
  | .cos => P.C
  | .tan => fun z => P.S z / P.C z
  | .cot => fun z => P.C z / P.S z
  | .sec => fun z => (P.C z)⁻¹
  | .csc => fun z => (P.S z)⁻¹

/-- Domain of the unpowered head, before any cancellations. In particular a
reciprocal head's pole is excluded even when its outer order is nonnegative. -/
def AnglePair.headRegular (P : AnglePair K) (f : AngleHead) (z : K) : Prop :=
  match f with
  | .sin | .cos => True
  | .tan | .sec => P.C z ≠ 0
  | .cot | .csc => P.S z ≠ 0

/-- The sine and cosine orders after normalization. -/
def AngleHead.orders (f : AngleHead) (m : ℤ) : ℤ × ℤ :=
  match f with
  | .sin => (m,0)
  | .cos => (0,m)
  | .tan => (m,-m)
  | .cot => (-m,m)
  | .sec => (0,-m)
  | .csc => (-m,0)

theorem AngleHead.nonnegative_order (f : AngleHead) (m : ℤ) :
    0 ≤ (f.orders m).1 ∨ 0 ≤ (f.orders m).2 := by
  cases f <;> simp [AngleHead.orders] <;> omega

/-- The value and regularity of the normalized powers, on the original domain. -/
theorem AnglePair.head_normal_form (P : AnglePair K) (f : AngleHead) (z : K) (m : ℤ)
    (hf : P.headRegular f z) (hm : PowerRegular (P.head f z) m) :
    let e := f.orders m
    PowerRegular (P.S z) e.1 ∧ PowerRegular (P.C z) e.2 ∧
      P.head f z ^ m = P.pairedPower e.1 e.2 z := by
  cases f
  · exact ⟨hm, .inr le_rfl, by simp [head, pairedPower, AngleHead.orders]⟩
  · exact ⟨.inr le_rfl, hm, by simp [head, pairedPower, AngleHead.orders]⟩
  · exact ⟨hm.imp_left (fun hn h => hn (by simp [head, h])), .inl hf,
      by simp [head, pairedPower, AngleHead.orders, div_zpow, zpow_neg, div_eq_mul_inv, mul_zpow, inv_zpow]⟩
  · exact ⟨.inl hf, hm.imp_left (fun hn h => hn (by simp [head, h])),
      by simp [head, pairedPower, AngleHead.orders, div_zpow, zpow_neg, div_eq_mul_inv, mul_zpow, inv_zpow, mul_comm]⟩
  · exact ⟨.inr le_rfl, .inl hf, by simp [head, pairedPower, AngleHead.orders, inv_zpow, zpow_neg]⟩
  · exact ⟨.inl hf, .inr le_rfl, by simp [head, pairedPower, AngleHead.orders, inv_zpow, zpow_neg]⟩

/-- Reflection changes only the odd member of the pair. The coefficient
`(-1)^m` is constant and is never used as a divisor. -/
theorem AnglePair.reflect (P : AnglePair K) (m n : ℤ) (z : K) :
    P.pairedPower m n (-z) = (-1 : K)^m * P.pairedPower m n z := by
  rw [pairedPower, pairedPower, P.sneg, P.cneg, ← neg_one_mul (P.S z), mul_zpow, mul_assoc]

end OSR.RubiExtension
