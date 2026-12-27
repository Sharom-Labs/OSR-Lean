module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ScaledBase

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: the factor of `(d x)^m` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
/-- `rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting` with `arctan(c x^n)` in the remaining integral, where RUBI has `arctan(c x)`. -/
def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected : CalculusRule := {rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting with
  id := rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.id ++ "Corrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  conditions := [.int (.fn "k" (.args [.var "m"])), .or (.int (.var "m")) (.gt (.var "d") (.int 0))]}

noncomputable def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads : List HeadSemantics := []

/-- The factor `(d x)^(m - k)/x^(m - k)` is locally constant. -/
theorem rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined (d * u) p → P.powDefined u p) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.conditions rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.body rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.result rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at hc hF ⊢
  slope_values [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨⟨hk, j, hj⟩, hd⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have hX : P.powDefined x m := by
    rcases hd with ⟨i, hi⟩ | hd
    · exact hi ▸ L.pow.int_defined _ _ t0
    · exact hs _ _ _ (by tauto) hU
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have d1 : P.powDefined (d * x) (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hU
  have d2 : P.powDefined x (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hX
  have d3 : P.powDefined d (I.ext.fn "k" [m]) := hj ▸ L.pow.int_defined _ _ d0
  have sh : ∀ z, z ≠ 0 → P.pow z m = P.pow z (m + -1 * I.ext.fn "k" [m]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y0 := L.alg.ne_zero _ _ d2
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    try ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp

theorem rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected_holds_real : rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads], fun E _ => rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)
    fun _ _ _ hd h => powDefined_of_eq_pos_mul_real h hd rfl⟩

theorem rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected_holds_complex : rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected.heads], fun E _ => rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)
    fun _ _ _ => pow_defined_of_scaled_complex⟩

/-- `rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting` with `arctan(1/(c x^n))` in the remaining integral, where RUBI has `arctan(1/(c x))`. -/
def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected : CalculusRule := {rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting with
  id := rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.id ++ "Corrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))]
  conditions := [.int (.fn "k" (.args [.var "m"])), .or (.int (.var "m")) (.gt (.var "d") (.int 0))]}

noncomputable def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads : List HeadSemantics := []

/-- The factor `(d x)^(m - k)/x^(m - k)` is locally constant. -/
theorem rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined (d * u) p → P.powDefined u p) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.conditions rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.body rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.result rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at hc hF ⊢
  slope_values [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨⟨hk, j, hj⟩, hd⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have hX : P.powDefined x m := by
    rcases hd with ⟨i, hi⟩ | hd
    · exact hi ▸ L.pow.int_defined _ _ t0
    · exact hs _ _ _ (by tauto) hU
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have d1 : P.powDefined (d * x) (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hU
  have d2 : P.powDefined x (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hX
  have d3 : P.powDefined d (I.ext.fn "k" [m]) := hj ▸ L.pow.int_defined _ _ d0
  have sh : ∀ z, z ≠ 0 → P.pow z m = P.pow z (m + -1 * I.ext.fn "k" [m]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y0 := L.alg.ne_zero _ _ d2
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    try ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp

theorem rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected_holds_real : rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads], fun E _ => rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)
    fun _ _ _ hd h => powDefined_of_eq_pos_mul_real h hd rfl⟩

theorem rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected_holds_complex : rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected.heads], fun E _ => rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)
    fun _ _ _ => pow_defined_of_scaled_complex⟩

end

end OSR.Rubi
