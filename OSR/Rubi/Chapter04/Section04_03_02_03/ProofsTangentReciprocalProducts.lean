module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedRules001To008
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Integral-order transfers between tangent and cotangent

An unchanged weighted power may have any order. Reciprocal base transport
handles the outer tangent power without a separate integral-order condition.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Transfer only the powers whose orders are used by the factorization. -/
def rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder : CalculusRule := { rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting with
  id := "integration.rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n:2"
  conditions := [.int (.var "m"), .int (.var "n")] }

private theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.conditions
      rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.body rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.result
      rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder, rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.tan_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.fn .cot (e + f * x) = (c + d * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .cot (e + f * t)) p = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  generalize c + d * I.tan (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder_holds_real : rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder_holds_complex : rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewritingAtAnyOuterOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Transfer only the powers whose orders are used by the factorization. -/
def rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder : CalculusRule := { rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting with
  id := "integration.rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n:3"
  conditions := [.int (.var "m"), .int (.var "n")] }

private theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.conditions
      rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.body rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.result
      rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder, rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.tan (e + f * x) = (c + d * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.tan_of _ c0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.tan (e + f * t)) p = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  generalize c + d * I.fn .cot (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder_holds_real : rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder_holds_complex : rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewritingAtAnyOuterOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Transfer only the powers whose orders are used by the factorization. -/
def rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder : CalculusRule := { rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting with
  id := "integration.rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n:6"
  conditions := [.int (.var "m")] }

private theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (J : InverseAndHalfIntegerPowerLaws I P) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.conditions
      rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.body rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.result
      rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder, rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h5] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have ht : ∀ x, I.fn .cot (e + f*x) = (I.tan (e + f*x))⁻¹ := fun x => by simp [fc.cot_eq, fc.tan_eq, mul_inv_rev]
  have him : ∀ x, P.powDefined (I.tan (e + f*x)) p →
      P.powDefined (I.fn .cot (e + f*x)) p ∧
        P.pow (I.fn .cot (e + f*x)) p = (P.pow (I.tan (e + f*x)) p)⁻¹ := by
    intro x hx
    have h := A.mul_int _ _ (-1) hx
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg, zpow_one] at h
    rw [ht]
    obtain ⟨hd, he⟩ := J.inv _ _ h.1
    simpa only [neg_neg, he, h.2] using And.intro hd he
  have hPow : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (e + f*x)) ((M0 : 𝕜) + p) :=
    h2.mono fun x hx => K.defined_of_eq_add_int M0 (him x hx).1 (add_comm _ _)
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h4, h6, hPow] with x s0 c0 h4x h6x hp
      first
        | exact fc.cot_of _ s0
        | exact h6x
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | exact hp
        | exact Or.inl (A.ne_zero _ _ hp)
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have he := (him t h2.self_of_nhds).2
  have hc0 := z1 t s0 c0
  refine h.congr_deriv ?_
  rw [e1 t s0 c0, K.pow_eq_pow_mul_zpow M0 hc0 (add_comm _ _), he, mul_zpow]
  have htan := A.ne_zero _ _ h2.self_of_nhds
  field_simp

theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder_holds_real : rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real (InverseAndHalfIntegerPowerLaws.real .none) PowerAlgebraLaws.real

theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder_holds_complex : rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex (InverseAndHalfIntegerPowerLaws.complex .none) PowerAlgebraLaws.complex


/-- The source power already ensures the nonzero scale and defines its shift. -/
def rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain : CalculusRule := { rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting with
  id := "integration.rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n.m:5"
  conditions := [.int (.var "n")] }

private theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.conditions
      rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.body
      rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.result rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain, rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .cot (e + f * x)) k := by tauto
  have e1 (z : 𝕜) (h : I.tan z ≠ 0) :
      c + d * I.fn .cot z = (d + c * I.tan z) * (I.tan z)⁻¹ := by
    have e2 : I.fn .cot z = (I.tan z)⁻¹ := by
      rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
    rw [e2]
    field_simp
    ring
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.tan (e + f * x)) k :=
    (hb1.and hb2).mono fun x h => K.int_defined _ k (left_ne_zero_of_mul
      (e1 _ (right_ne_zero_of_mul (K.ne_zero _ _ h.1)) ▸ K.ne_zero _ _ h.2))
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) (p + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  refine ⟨by tauto, fun Φ h1 => ⟨K.int_defined _ k (left_ne_zero_of_mul (K.ne_zero _ _ hb1.self_of_nhds)), ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have hT0 := right_ne_zero_of_mul hb0
  rw [e1 _ hT0, K.pow_eq_pow_mul_zpow (p := p) (-k) hb0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hT0
  field_simp

theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_real : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_off_all_cuts : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.HoldsOffAllCuts .complex :=
  rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin


theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_complex : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingOnSourceDomain_holds_off_all_cuts

end OSR.Rubi
