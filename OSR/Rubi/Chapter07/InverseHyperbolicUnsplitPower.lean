module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.Toolkit

/-! # Inverse hyperbolic coordinates without splitting a powered base -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem unscaled_hyperbolic_coordinate (K : PowerDerivativeLaws I P)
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

/-- Put the inverse coordinate inside the power before differentiating. -/
def rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower : CalculusRule :=
  { rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution with
    id := "integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower"
    conditions := [.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
    result := .app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))) (.var "I1")
    integrals := [("I1", scaledHyperbolicIntegrand .sinh .cosh)]
    description := "Substitute the inverse hyperbolic coordinate without splitting the powered base" }

private theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.conditions rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.body
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.result rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.integrals rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, scaledHyperbolicIntegrand, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  obtain ⟨hM, hB, hN⟩ := hF
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hB
    (fun x => by ring)
  have hj := hr.2.self_of_nhds
  have hderiv := ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hB.self_of_nhds (by ring)
  obtain ⟨hnear, hder⟩ := unscaled_hyperbolic_coordinate K (mul_ne_zero hcs.1 hcs.2) hj hderiv
    (fc.sinh _).continuousAt (iv.sinh_arcsinh _ hB.self_of_nhds)
    (iv.cosh_arcsinh _ hB.self_of_nhds) hM.self_of_nhds hN.self_of_nhds
  simp [fc.sinh_def, fc.cosh_def, hcs.1, hcs.2]
  refine ⟨⟨hB, hnear.mono (fun _ h => h.1), hnear.mono (fun _ h => h.2)⟩, fun F hF => ?_⟩
  simpa only [mul_inv_rev] using hder (F "I1") hF

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_real :
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real TrigAndExpLaws.real

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_complex :
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower.HoldsForAllExponents .complex :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex InverseFunctionValueLaws.complex TrigAndExpLaws.complex

/-- Put the inverse coordinate inside the power before differentiating. -/
def rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower : CalculusRule :=
  { rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution with
    id := "integration.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower"
    conditions := [.ne (.var "b") (.int 0)]
    result := .app2 .mul (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))) (.var "I1")
    integrals := [("I1", scaledHyperbolicIntegrand .cosh .sinh)]
    description := "Substitute the inverse hyperbolic coordinate without splitting the powered base" }

private theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (chc : ArccoshDerivativeLaws I) (cv : ArccoshValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.conditions rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.body
      rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.result rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.integrals rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.substs := by
  intro env hcs t hF
  simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower, rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution, scaledHyperbolicIntegrand, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  obtain ⟨hM, hB, hN⟩ := hF
  have hc : c ≠ 0 := by
    rintro rfl
    exact chc.zero (by simpa using hB.self_of_nhds)
  have hr := chc.eventually_sqrt_factors_defined_ne_zero ic hB
  have hr₁ := hr.2.self_of_nhds.1
  have hr₂ := hr.2.self_of_nhds.2
  have hj := mul_ne_zero hr₁ hr₂
  have hminus := ic.radicand_ne_zero_of_root_ne_zero hr.1.self_of_nhds.1 hr₁
  have hderiv : HasDerivAt (I.fn .arccosh) _ (c * t) := chc.arccosh _ hB.self_of_nhds hminus
  rw [← mul_inv] at hderiv
  obtain ⟨hnear, hder⟩ := unscaled_hyperbolic_coordinate K (mul_ne_zero hcs hc) hj hderiv
    (fc.cosh _).continuousAt (cv.cosh_arccosh _ hB.self_of_nhds)
    (cv.sinh_arccosh _ hB.self_of_nhds) hM.self_of_nhds hN.self_of_nhds
  simp [fc.cosh_def, fc.sinh_def, hcs, hc]
  refine ⟨⟨hB, hnear.mono (fun _ h => h.1), hnear.mono (fun _ h => h.2)⟩, fun F hF => ?_⟩
  simpa only [mul_inv_rev] using hder (F "I1") hF

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_real :
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.HoldsForAllExponents .real :=
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.real
    InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real ArccoshValueLaws.real TrigAndExpLaws.real

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_complex :
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower.HoldsForAllExponents .complex :=
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionWithUnsplitPower_holds_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex ArccoshValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
