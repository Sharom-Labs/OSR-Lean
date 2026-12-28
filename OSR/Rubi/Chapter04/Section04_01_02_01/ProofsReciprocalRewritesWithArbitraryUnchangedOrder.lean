module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Reciprocal sine and cosine rewrites with arbitrary untouched order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Only the order of the factored power needs to be integral; `n` is unchanged. -/
def rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder : CalculusRule := { rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:96"
    conditions := [.int (.var "m")] }

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.conditions
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.body rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.result
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder, rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 →
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact fc.csc_of _ s0
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder_holds_real : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder_holds_complex : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithArbitraryUnchangedOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Only the order of the factored power needs to be integral; `n` is unchanged. -/
def rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder : CalculusRule := { rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting with
    id := "integration.rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:97"
    conditions := [.int (.var "m")] }

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.conditions
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.body rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.result
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder, rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.fn .sec (e + f * x) ≠ 0 := by
    intro x c0
    simp [fc.sec_eq, *]
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 →
      b + a * I.fn .sec (e + f * x) = (a + b * I.cos (e + f * x)) * I.fn .sec (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h1, h3] with x c0 h1x h3x
      first
        | exact fc.sec_of _ c0
        | exact h3x
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x c0)))
        | exact K.int_defined _ _ (by simp [fc.sec_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.sec_eq, *]))
  have c0 := hc.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t c0]
  generalize P.pow (c + d * I.fn .sec (e + f * t)) n = W at *
  generalize a + b * I.cos (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder_holds_real : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder_holds_complex : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewritingWithArbitraryUnchangedOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
