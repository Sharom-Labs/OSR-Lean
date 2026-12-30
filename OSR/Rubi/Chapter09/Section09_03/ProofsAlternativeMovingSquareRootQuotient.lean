module

public import OSR.Rubi.Chapter09.Section09_03.ProofsSquareRootQuotientCoverage
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16
local notation "ordinary" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution
local notation "stationary" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient

private theorem alternativeSameSource : ∀ v ∈ [stationary, ordinary],
    v.x = (written).x ∧ v.body = (written).body ∧ v.independent = (written).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

private theorem regular_of_moving {K : Type*} [Field K] [CharZero K] (env : String → K) (t : K)
    (htie : env "C" * env "d" * env "f" + -(env "A" * env "e" * env "g") = 0)
    (hsum : env "e" * env "f" + env "d" * env "g" = 0)
    (hmove : env "e" * env "f" + (-1) * (env "d" * env "g") ≠ 0)
    (hden : env "A" + env "C" * t ^ 2 ≠ 0) : env "C" ≠ 0 := by
  have hef : env "e" * env "f" ≠ 0 := by
    intro hz
    rw [hz, zero_add] at hsum
    simp [hz, hsum] at hmove
  have hdg : env "d" * env "g" ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hsum
    exact hef hsum
  intro hc
  have ha : env "A" = 0 := by
    rcases mul_eq_zero.mp (show env "A" * env "e" * env "g" = 0 by simpa [hc] using htie) with h | h
    · exact (mul_eq_zero.mp h).resolve_right (left_ne_zero_of_mul hef)
    · exact (right_ne_zero_of_mul hdg h).elim
  simp [ha,hc] at hden

/-- The ordinary written formula is also a valid moving case for the even quadratic. -/
theorem rubi09_03Rule002_ordinary_and_stationary_cover_real :
    CalculusRule.CoveredByVariants written [] [stationary, ordinary] .real := by
  refine ⟨by simp, alternativeSameSource,
    rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_covered_by_variants_real.2.2.1, ?_⟩
  intro E _
  refine CoverageReading.coversAt_of_eq_or_ne
    (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
  · intro env t ht hz
    refine ⟨?_, ht.2⟩
    simpa [CoverageReading.real, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
  · intro env t ht hn
    refine ⟨?_, ht.2⟩
    have h1 := ht.1 _ List.mem_cons_self
    have h2 := ht.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hF := ht.2.self_of_nhds
    simp [CoverageReading.real, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update, PowerExtension.realWithHeads,
      PowerExtension.real, Real.rpow_natCast] at h1 h2 hF ⊢
    have hden := hF.2.elim id (fun h => h.elim ne_of_gt And.left)
    exact ⟨h1, h2, regular_of_moving env t h1 h2 hn hden, by simpa using hn⟩

/-- The ordinary written formula is also a valid moving case for the even quadratic. -/
theorem rubi09_03Rule002_ordinary_and_stationary_cover_complex :
    CalculusRule.CoveredByVariants written [] [stationary, ordinary] .complex := by
  refine ⟨by simp, alternativeSameSource,
    rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_covered_by_variants_complex.2.2.1, ?_⟩
  intro E _
  refine CoverageReading.coversAt_of_eq_or_ne
    (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
  · intro env t ht hz
    refine ⟨?_, ht.2⟩
    simpa [CoverageReading.complex, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hz
  · intro env t ht hn
    refine ⟨?_, ht.2⟩
    have h1 := ht.1 _ List.mem_cons_self
    have h2 := ht.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hF := ht.2.self_of_nhds
    simp [CoverageReading.complex, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Function.update, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.cpow_natCast, PrincipalDomain.complex, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables] at h1 h2 hF ⊢
    have hden := hF.2.elim id (fun h => h.elim Complex.slitPlane_ne_zero And.left)
    exact ⟨h1, h2, regular_of_moving env t h1 h2 hn hden, by simpa using hn⟩

end OSR.Rubi
