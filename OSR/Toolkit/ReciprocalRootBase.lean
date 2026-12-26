module

public import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# `x` as `1/(b y^k)`

Under the substitution `y = 1/(b x)^(1/k)`, `EqualValues.reciprocal_root_base` reads `x` as `b^(-1) y^(-k)`, for every `b ≠ 0`.
A power of `x` with any exponent then keeps its base, and nothing has to leave the power.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {env : String → 𝕜} {v w y : 𝕜} {x m b : String} {q : ℚ}

/-- `x = b^(-1) y^(-k)`, where `b x = y^(-k)`. -/
theorem EqualValues.reciprocal_root_base (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0) (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y⁻¹) (.var x)
      (.app2 .mul (.pow (.var b) (.int (-1)))
        (.pow (.var x) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))))) := by
  intro _
  obtain ⟨d1, d2⟩ := r.den y⁻¹
  have hi : y⁻¹ ≠ 0 := inv_ne_zero r.ne
  have hbase := r.base
  simp only [evalWithPowers, Function.update_self, Function.update_of_ne hbx] at hbase
  have hq : (-1 : 𝕜) * q.den = ((-q.den : ℤ) : 𝕜) := by push_cast; ring
  have p1 : P.powDefined y⁻¹ (-1 * q.den) := hq ▸ K.int_defined _ _ hi
  have p2 : P.pow y⁻¹ (-1 * q.den) = y ^ q.den := by
    rw [hq, K.pow_int, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
  have p3 : P.powDefined (env b) (-1) := by simpa using K.int_defined (env b) (-1) hb
  simp only [evalWithPowers] at d2
  simp only [DefinedWithPowers] at d1
  simp only [DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne hbx, d1, d2, p1, p2, p3, K.pow_neg_one, Int.cast_neg, Int.cast_one, ← hbase,
    inv_mul_cancel_left₀ hb, and_true, or_true]

end OSR.Toolkit
