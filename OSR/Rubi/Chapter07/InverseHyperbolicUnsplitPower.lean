module

public import OSR.FractionalPower.Toolkit

/-! # Inverse hyperbolic coordinates without splitting a powered base -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A scaled inverse coordinate preserves the base, so its power requires no factorization law. -/
theorem unscaled_hyperbolic_coordinate (K : PowerDerivativeLaws I P)
    {a b c t m n j : 𝕜} {g v w : 𝕜 → 𝕜} (hbc : b * c ≠ 0) (hj : j ≠ 0)
    (hg : HasDerivAt g j⁻¹ (c * t))
    (hv : ContinuousAt v (g (c * t))) (hvt : v (g (c * t)) = c * t)
    (hwt : w (g (c * t)) = j)
    (hm : P.powDefined t m) (hn : P.powDefined (a + b * g (c * t)) n) :
    let y := a + b * g (c * t)
    let z := fun u : 𝕜 => -(a * b⁻¹) + u * b⁻¹
    (∀ᶠ u in 𝓝 y, P.powDefined u n ∧ P.powDefined (c⁻¹ * v (z u)) m) ∧
    ∀ F : 𝕜 → 𝕜, HasDerivAt F (P.pow y n * P.pow (c⁻¹ * v (z y)) m * w (z y)) y →
      HasDerivAt (fun x => (b * c)⁻¹ * F (a + b * g (c * x)))
        (P.pow t m * P.pow y n) t := by
  dsimp only
  have hb := left_ne_zero_of_mul hbc
  have hc := right_ne_zero_of_mul hbc
  have hz : -(a * b⁻¹) + (a + b * g (c * t)) * b⁻¹ = g (c * t) := by
    field_simp; ring
  have hz' : c⁻¹ * v (-(a * b⁻¹) + (a + b * g (c * t)) * b⁻¹) = t := by
    rw [hz, hvt]; field_simp
  have hcont : ContinuousAt (fun u => c⁻¹ * v (-(a * b⁻¹) + u * b⁻¹)) (a + b * g (c * t)) := by
    refine continuousAt_const.mul (ContinuousAt.comp ?_ ?_)
    · rwa [hz]
    · fun_prop
  constructor
  · refine (K.defined_nhds _ _ hn).and (hcont.eventually (p := fun u => P.powDefined u m) ?_)
    dsimp only
    rw [hz']
    exact K.defined_nhds _ _ hm
  · intro F hF
    have hd : HasDerivAt (fun x => a + b * g (c * x)) (b * (j⁻¹ * c)) t := by
      simpa only [mul_one, Function.comp_apply] using ((hg.comp t ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
    refine ((hF.comp t hd).const_mul (b * c)⁻¹).congr_deriv ?_
    rw [hz', hz, hwt]
    field_simp

/-- The inverse coordinate, with its scale retained inside the powered base. -/
abbrev scaledHyperbolicIntegrand (v w : UnaryOperation) : Expr :=
  let z := .app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1))))
    (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))
  .app2 .mul (.app2 .mul (.pow (.var "x") (.var "n"))
    (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 v z)) (.var "m"))) (.app1 w z)

end OSR.Rubi
