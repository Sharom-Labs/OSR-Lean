module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.RealScaledPowerReduction
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WithoutHeads

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The unchanged weight for the four binomial-phase hyperbolic scale rules. -/
def binomialHyperbolicWeight (op : UnaryOperation) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")

/-- At negative scale the source admits a square root on the entire negative half-line. -/
noncomputable def hyperbolicScaleWitness (s : String) : ℝ :=
  if s = "e" then -1 else if s = "m" then 1/2 else if s = "b" ∨ s = "d" then 0 else 1

/-- The weight has a value there: its hyperbolic argument is the constant 1. -/
theorem hyperbolicScaleWitness_body (op : UnaryOperation) (hop : op = .tanh ∨ op = .coth ∨ op = .sech ∨ op = .csch)
    {v : ℝ} (hv : v < 0) : DefinedWithPowers .real .real (Function.update hyperbolicScaleWitness "x" v)
      (.app2 .mul (scaledPower "e" "m") (binomialHyperbolicWeight op)) := by
  have hn : PowerExtension.real.powDefined v 1 := .inr ⟨hv.ne, 1, by norm_num⟩
  have hm : PowerExtension.real.powDefined (-v) (1/2) := .inl (neg_pos.mpr hv)
  have hp : PowerExtension.real.powDefined 1 1 := .inl one_pos
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [DefinedWithPowers, evalWithPowers, scaledPower, binomialHyperbolicWeight,
    hyperbolicScaleWitness, Function.update, Expr.closed, Bool.false_eq_true, false_and, false_or,
    true_and, String.reduceEq, ite_true, ite_false, or_false, false_or, neg_one_mul, hm, hn,
    zero_mul, add_zero, hp, and_true, dite_true, dite_false]
  all_goals first | trivial | exact (Real.sinh_pos_iff.2 one_pos).ne'

/-- The signed unscaled square root has no value at `x = -1`, regardless of the displayed cofactor. -/
theorem hyperbolic_scaled_power_not_holds (r : CalculusRule) (op : UnaryOperation)
    (hop : op = .tanh ∨ op = .coth ∨ op = .sech ∨ op = .csch) (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hc : r.conditions = []) (hex : r.excluded = []) (hcut : r.offCutReal = [])
    (hF : r.body = .app2 .mul (scaledPower "e" "m") (binomialHyperbolicWeight op))
    (hG : ("I1", .app2 .mul (.pow (.var "x") (.var "m")) (binomialHyperbolicWeight op)) ∈ r.integrals) :
    ¬ r.HoldsForAllExponentsWithHeads [] .real := by
  let E : HeadInterpretation ℝ :=
    { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  intro h
  have hh := h.2 E (by simp [HeadInterpretation.Admits])
  simp only [hcut, CalculusRule.HoldsOffBranchCutsWithPowers,
    hex, CalculusRule.HoldsAwayFromExcludedPointsWithPowers] at hh
  have er := evalWithPowers_and_definedWithPowers_withHeadInterpretation PowerExtension.real E
  refine not_holdsOnDomain_of_reduction_residual_undefined (I := I) (P := P) hs
    hyperbolicScaleWitness (-1) (by simp [hc]) ?_ _ hG ?_ hh
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    rw [hx, hF]
    exact (er _ (show headFree (.app2 .mul (scaledPower "e" "m") (binomialHyperbolicWeight op)) = true by
      cases op <;> rfl)).2.2 (hyperbolicScaleWitness_body op hop hv)
  · rw [hx]
    intro hg
    have ⟨hm, _⟩ := (er _ (show headFree (.app2 .mul (.pow (.var "x") (.var "m"))
      (binomialHyperbolicWeight op)) = true by cases op <;> rfl)).2.1 hg
    simp only [DefinedWithPowers, evalWithPowers, Function.update, hyperbolicScaleWitness,
      String.reduceEq, ite_true, ite_false, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, dite_true, dite_false] at hm
    rcases hm with h | ⟨_, j, hj⟩
    · norm_num at h
    · have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
      have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
      omega

end OSR.Toolkit
