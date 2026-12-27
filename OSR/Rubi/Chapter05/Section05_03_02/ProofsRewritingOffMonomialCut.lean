module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules021To022OfXPowerByRewriting
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases

/-! # Factoring out the monomial scale on the slit plane -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The target monomial is defined at every point of the slit plane. -/
def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut : CalculusRule := { rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected with
  id := "integration.rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:17"
  offCutComplex := [.var "x"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))] }

def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut.heads : List HeadSemantics := []

theorem rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut_holds_complex :
    rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut.HoldsForAllExponentsWithHeads rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts
    (r := rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut) (e := .var "x") (es := []) (ps := [])
    (by decide) (by simp [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut.heads, AllHeadsHaveMeaning]) ?_ (.inl rfl) ?_
  · intro E
    refine branchCutsAreThin_of_varying_bases fun env _ t _ _ e he => ?_
    rcases List.mem_singleton.1 he with rfl
    refine ⟨Filter.Eventually.of_forall (fun _ => trivial), fun _ => 1, ?_⟩
    exact Filter.Eventually.of_forall fun v => ⟨by simpa [exprValue] using hasDerivAt_id' v, one_ne_zero⟩
  intro E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := [(.var "x", .var "m")])
    (restrictedIntegrandHasValueAndPowers_complex E _ _ [.var "x"] [] _ (by simp)) _ (by rfl) (by decide)
    fun env hc x hN hdX => ?_
  have hX := hdX (.var "x", .var "m") (by simp)
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true] at hc hF hX ⊢
  slope_values [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedAwayFromMonomialCut] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : ℂ) := by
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
  · field_simp <;> ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp
    dsimp only [P, I]
    generalize (PowerExtension.complexWithHeads E).pow (d * x) q = A
    generalize (PowerExtension.complexWithHeads E).pow x q = B
    ring

/-- The target monomial is defined at every point of the slit plane. -/
def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut : CalculusRule := { rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected with
  id := "integration.rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:18"
  offCutComplex := [.var "x"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))] }

def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut.heads : List HeadSemantics := []

theorem rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut_holds_complex :
    rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut.HoldsForAllExponentsWithHeads rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts
    (r := rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut) (e := .var "x") (es := []) (ps := [])
    (by decide) (by simp [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut.heads, AllHeadsHaveMeaning]) ?_ (.inl rfl) ?_
  · intro E
    refine branchCutsAreThin_of_varying_bases fun env _ t _ _ e he => ?_
    rcases List.mem_singleton.1 he with rfl
    refine ⟨Filter.Eventually.of_forall (fun _ => trivial), fun _ => 1, ?_⟩
    exact Filter.Eventually.of_forall fun v => ⟨by simpa [exprValue] using hasDerivAt_id' v, one_ne_zero⟩
  intro E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := [(.var "x", .var "m")])
    (restrictedIntegrandHasValueAndPowers_complex E _ _ [.var "x"] [] _ (by simp)) _ (by rfl) (by decide)
    fun env hc x hN hdX => ?_
  have hX := hdX (.var "x", .var "m") (by simp)
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true] at hc hF hX ⊢
  slope_values [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedAwayFromMonomialCut] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : ℂ) := by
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
  · field_simp <;> ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp
    dsimp only [P, I]
    generalize (PowerExtension.complexWithHeads E).pow (d * x) q = A
    generalize (PowerExtension.complexWithHeads E).pow x q = B
    ring

end OSR.Rubi
