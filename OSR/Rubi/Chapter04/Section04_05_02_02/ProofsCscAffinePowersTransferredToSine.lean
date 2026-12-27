module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules038To039OfCscPowerAndTwoPowersOfLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Move two integer affine powers through the cosecant denominator. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders : CalculusRule := { rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate with
  id := "integration.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders"
  conditions := [.int (.var "m"), .int (.var "n")] }

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.conditions
      rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.body
      rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.result rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hi
  obtain rfl := (I.toInt?_eq _ _).1 hj
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) i := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .csc (e + f * x)) j := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb4.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * I.sin (e + f * x)) i :=
    (hb2.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.sin (e + f * x)) j :=
    (hb3.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb7 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) (i + j + p) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (i + j) h (by push_cast; ring)
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul h10
  have hg1 : P.powDefined g ((i : 𝕜) + j) := by
    rw [show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring]
    exact K.int_defined _ _ hg0
  have hg2 : P.pow g ((i : 𝕜) + j) ≠ 0 := by
    rw [show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
    exact zpow_ne_zero _ hg0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  rw [e1 _ _ _ hs0, e1 _ _ _ hs0, K.pow_eq_pow_mul_zpow (p := p) (i + j) h10 (by push_cast; ring),
    show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring, tri.2.2.1]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hg0]
  have h3 := zpow_ne_zero i hg0
  have h4 := zpow_ne_zero j hg0
  field_simp

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders_holds_real : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders_holds_complex : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegerAffineOrders_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

end OSR.Rubi
