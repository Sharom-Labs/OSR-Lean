module

public import OSR.Toolkit.CarriedIntegrand

@[expose] public section

/-! Use `y = 1/x` to absorb the entire `x⁻²` factor of `(f x)⁻²` into the Jacobian.
The factor `f⁻²` remains, and the other factors are carried without differentiating them. -/

namespace OSR.FractionalPower

open OSR

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {env : String → 𝕜} {v : 𝕜} {x f m : String} {a a' : Expr}

/-- The two assignments agree on `x` after the reciprocal is read on the target side. -/
theorem EqualValues.reciprocal_variable (K : PowerDerivativeLaws I P) (hv : v ≠ 0) :
    EqualValues I P (Function.update env x v) (Function.update env x v⁻¹)
      (.var x) (.pow (.var x) (.int (-1))) := fun _ => by
  simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hv]

/-- The domain of the source weight guarantees that both scale and coordinate are nonzero. -/
theorem PowerDerivativeLaws.nonzero_of_scaled_variable_power (K : PowerDerivativeLaws I P)
    (hf : f ≠ x) (hm : m ≠ x)
    (h : DefinedWithPowers I P (Function.update env x v)
      (.pow (.app2 .mul (.var f) (.var x)) (.var m))) : env f ≠ 0 ∧ v ≠ 0 := by
  have h' : P.powDefined (env f * v) (env m) := by
    simpa [DefinedWithPowers, Expr.closed, evalWithPowers, hf, hm] using h
  exact mul_ne_zero_iff.mp (K.ne_zero _ _ h')

/-- Carry `(f x)⁻² A(x)` across the reciprocal substitution as `f⁻² A(1/y)`. -/
theorem EqualValuesUpToFactor.scaled_square_weight_of_reciprocal (K : PowerDerivativeLaws I P)
    (hf : f ≠ x) (hm : m ≠ x) (hn : env m = -2)
    (ha : EqualValues I P (Function.update env x v) (Function.update env x v⁻¹) a a') :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.app2 .mul (.pow (.app2 .mul (.var f) (.var x)) (.var m)) a)
      (.app2 .mul (.pow (.var f) (.int (-2))) a') := by
  intro h
  obtain ⟨h0, _⟩ := K.nonzero_of_scaled_variable_power hf hm h.1
  obtain ⟨hd, he⟩ := ha h.2
  refine ⟨⟨?_, hd⟩, ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, hf, h0]
  · simp only [evalWithPowers, Function.update_of_ne hf, Function.update_of_ne hm, Function.update_self, hn, he]
    have hp (u : 𝕜) : P.pow u (-2) = (u ^ 2)⁻¹ := by
      simpa using K.pow_int u (-2)
    norm_num only [Int.cast_neg, Int.cast_ofNat]
    rw [hp, hp, mul_pow, mul_inv]
    ring

end OSR.FractionalPower
