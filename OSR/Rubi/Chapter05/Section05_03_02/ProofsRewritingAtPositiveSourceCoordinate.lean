module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules021To022OfXPowerByRewriting
import OSR.Toolkit.LocallyConstantBases

/-! # Factoring out the scale with a positive source coordinate -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A nonintegral source order forces the real coordinate to be positive. -/
def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate : CalculusRule := { rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected with
  id := "integration.rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:17"
  conditions := [.defined (.fn "k" (.args [.var "m"])), .gt (.var "d") (.int 0),
    .or (.nint (.var "m")) (.nint (.var "n"))] }

def rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate_holds_real :
    rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.HoldsForAllExponentsWithHeads rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrected, rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at hc hF ⊢
  slope_values [rubi05_03_02Rule021XPowerTimesPowerOfLinearInArctanOfXPowerRewritingCorrectedWithPositiveSourceCoordinate] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, true_and] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨hk, hd, hord⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have hd0 : 0 < d := hd
  have hn : P.powDefined x n := hE.1.1
  have hx : 0 < x := by
    rcases hord with h | h
    · apply (mul_pos_iff_of_pos_left hd0).1
      exact hU.elim id fun hh => (h hh.2).elim
    · exact hn.elim id fun hh => (h hh.2).elim
  let k := I.ext.fn "k" [m]
  let q := m + -1 * k
  have hX : P.powDefined x m := .inl hx
  have hD : P.powDefined d k := .inl hd0
  have hQ : P.powDefined x q := .inl hx
  have hUQ : P.powDefined (d * x) q := .inl (mul_pos hd0 hx)
  have eq1 : P.pow (d * x) q = P.pow d q * P.pow x q := Real.mul_rpow hd0.le hx.le
  have eq2 : P.pow d k * P.pow d q = P.pow d m := by
    change d ^ k * d ^ q = d ^ m
    rw [← Real.rpow_add hd0, show k + q = m by dsimp [q]; ring]
  have eq3 : P.pow (d * x) m = P.pow d m * P.pow x m := Real.mul_rpow hd0.le hx.le
  have q0 := L.alg.ne_zero _ _ hQ
  have hprod : P.pow d k * P.pow (d * x) q * (P.pow x q)⁻¹ = P.pow d m := by
    rw [eq1, mul_assoc, mul_assoc (P.pow d q),
      mul_inv_cancel₀ q0, mul_one, eq2]
  have hdne := ne_of_gt hd0
  have hxne := ne_of_gt hx
  dsimp only [I, P, k, q] at *
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    ring
  · rw [hprod, eq3]
    ring

/-- A nonintegral source order forces the real coordinate to be positive. -/
def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate : CalculusRule := { rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected with
  id := "integration.rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:18"
  conditions := [.defined (.fn "k" (.args [.var "m"])), .gt (.var "d") (.int 0),
    .or (.nint (.var "m")) (.nint (.var "n"))] }

def rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate_holds_real :
    rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.HoldsForAllExponentsWithHeads rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrected, rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at hc hF ⊢
  slope_values [rubi05_03_02Rule022XPowerTimesPowerOfLinearInArccotOfXPowerRewritingCorrectedWithPositiveSourceCoordinate] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, true_and] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨hk, hd, hord⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have hd0 : 0 < d := hd
  have hn : P.powDefined x n := hE.1.1.1
  have hx : 0 < x := by
    rcases hord with h | h
    · apply (mul_pos_iff_of_pos_left hd0).1
      exact hU.elim id fun hh => (h hh.2).elim
    · exact hn.elim id fun hh => (h hh.2).elim
  let k := I.ext.fn "k" [m]
  let q := m + -1 * k
  have hX : P.powDefined x m := .inl hx
  have hD : P.powDefined d k := .inl hd0
  have hQ : P.powDefined x q := .inl hx
  have hUQ : P.powDefined (d * x) q := .inl (mul_pos hd0 hx)
  have eq1 : P.pow (d * x) q = P.pow d q * P.pow x q := Real.mul_rpow hd0.le hx.le
  have eq2 : P.pow d k * P.pow d q = P.pow d m := by
    change d ^ k * d ^ q = d ^ m
    rw [← Real.rpow_add hd0, show k + q = m by dsimp [q]; ring]
  have eq3 : P.pow (d * x) m = P.pow d m * P.pow x m := Real.mul_rpow hd0.le hx.le
  have q0 := L.alg.ne_zero _ _ hQ
  have hprod : P.pow d k * P.pow (d * x) q * (P.pow x q)⁻¹ = P.pow d m := by
    rw [eq1, mul_assoc, mul_assoc (P.pow d q),
      mul_inv_cancel₀ q0, mul_one, eq2]
  have hdne := ne_of_gt hd0
  have hxne := ne_of_gt hx
  dsimp only [I, P, k, q] at *
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    ring
  · rw [hprod, eq3]
    ring

end OSR.Rubi
