module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRootSubstitutions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Substitute the quadratic itself, without first taking a root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Reparametrize the fourth-root coordinate by its fourth power. This keeps the
original power of the quadratic intact, so that negative bases at integral orders
need no extra sign or discriminant test. -/
def rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate : CalculusRule :=
  { rubi01_02_01_01Rule022QuadraticPowerSubstitution with
    id := "integration.rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate"
    conditions := [.or (.ne (.var "b") (.int 0)) (.ne (.var "c") (.int 0))]
    result := .app2 .mul
      (.app2 .mul
        (.app2 .root (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.int 2))
        (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "p"))
      (.pow (.app2 .root
        (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
          (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "x"))) (.int 2)) (.int (-1))))]
    substs := [("I1", .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))] }

/-- Reparametrize the cube-root coordinate by its cube; this gives the same
quadratic coordinate as the fourth-root rule. -/
def rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate : CalculusRule :=
  { rubi01_02_01_01Rule023QuadraticPowerSubstitution with
    id := "integration.rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate"
    conditions := rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.conditions
    result := rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.result
    integrals := rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.integrals
    substs := rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.substs }

/-- No semantic heads are used. -/
def rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.heads : List HeadSemantics := []
/-- No semantic heads are used. -/
def rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate.heads : List HeadSemantics := []

theorem rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.heads
      rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine Section01_02_01_01.quadratic_derivative_zeros_isolated E fun env h => ?_
    simpa [rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using h
  · refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
    simp only [rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate,
      rubi01_02_01_01Rule022QuadraticPowerSubstitution, undefinedAtZerosOf] at hc hF ⊢
    read_real at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    let w (v : ℝ) := b + 2 * c * v
    let Q (v : ℝ) := a + b * v + c * v ^ 2
    have w0 : w t ≠ 0 := hF.self_of_nhds.2
    have hw : Continuous w := by dsimp [w]; fun_prop
    have dQ : HasDerivAt Q (w t) t := by
      have d := (((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
      refine d.congr_deriv ?_
      norm_num [w]; ring
    have e : b ^ 2 + -1 * 4 * a * c + 4 * c * Q t = (w t) ^ 2 := by dsimp [Q, w]; ring
    refine ⟨Q, w t, |w t| / w t, dQ, .of_forall fun _ => trivial, fun _ => rfl, ?_, ?_, ?_⟩
    · have hz : Continuous fun y : ℝ => b ^ 2 + -1 * 4 * a * c + 4 * c * y := by fun_prop
      have hp : (PowerExtension.realWithHeads E).powDefined (Q t) p := hF.self_of_nhds.1
      have h0 : 0 < b ^ 2 + -1 * 4 * a * c + 4 * c * Q t := by rw [e]; positivity
      filter_upwards [hz.continuousAt.eventually_const_lt h0,
        eventually_powDefined_of_continuousAt E continuousAt_id hp] with y hy hp
      exact ⟨hp, hy.le, (Real.sqrt_pos.2 hy).ne'⟩
    · rw [e, Real.sqrt_sq_eq_abs]
      have h1 := abs_ne_zero.2 w0
      generalize (Q t) ^ p = Z
      field_simp
    · filter_upwards [hw.continuousAt.eventually (eventually_abs_eq_sign_mul w0)] with v ⟨v0, hv⟩ Φ
      refine ⟨⟨sq_nonneg _, v0⟩, ?_⟩
      change Real.sqrt (w v ^ 2) * (w v)⁻¹ * Φ "I1" (Q v) = |w t| / w t * Φ "I1" (Q v)
      rw [Real.sqrt_sq_eq_abs, hv]
      field_simp

theorem rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate.heads
      rubi01_02_01_01Rule023QuadraticPowerSubstitutionQuadraticCoordinate .real :=
  rubi01_02_01_01Rule022QuadraticPowerSubstitutionQuadraticCoordinate_holds_real

end OSR.Rubi
