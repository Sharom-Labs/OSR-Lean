module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
import OSR.Toolkit.AssumedExpansions
import OSR.Toolkit.MonomialPower

@[expose] public section
noncomputable section

/-! Reverse a real reciprocal trinomial using the square of the written monomial as scale. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "src" => rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting
local notation "Y" => Expr.pow (Expr.var "x") (Expr.var "n")
local notation "S" => Expr.pow Y (Expr.int 2)

/-- Keep the square scale separate from `x^m`; no nonintegrality test is needed. -/
def rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale : CalculusRule := { src with
  id := "integration.rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:92"
  integrals := [("I1", .app2 .mul
    (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") Y)) (.var "q")))
    (.app2 .mul (.pow S (.app2 .mul (.int (-1)) (.var "p")))
      (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") Y)) (.app2 .mul (.var "a") S)) (.var "p"))))]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn"))] }

private theorem reciprocal_at {a b c y p : ℝ} (hy : y ≠ 0)
    (h : PowerExtension.real.powDefined (a + b * y⁻¹ + c * (y⁻¹)^2) p) :
    PowerExtension.real.powDefined (c + b * y + a * y^2) p ∧
      (y^2) ^ (-p) * (c + b * y + a * y^2) ^ p = (a + b * y⁻¹ + c * (y⁻¹)^2) ^ p := by
  have hpos := sq_pos_of_ne_zero hy
  have e : a + b * y⁻¹ + c * (y⁻¹)^2 = (y^2)⁻¹ * (c + b * y + a * y^2) := by field_simp; ring
  rw [e] at h ⊢
  have hp := inv_pos.mpr hpos
  have h' : PowerExtension.real.powDefined (c + b * y + a * y^2) p :=
    h.imp (pos_of_mul_pos_right · hp.le) (fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩)
  refine ⟨h', ?_⟩
  have eqp := ((MonomialLaws.realWithHeads HeadInterpretation.none).mul
    (u := (y^2)⁻¹) (v := c + b * y + a * y^2) (p := p) ⟨.inl hp, rfl⟩ ⟨h', rfl⟩).2
  change ((y^2)⁻¹ * (c + b * y + a * y^2)) ^ p = ((y^2)⁻¹) ^ p * (c + b * y + a * y^2) ^ p at eqp
  rw [eqp, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale_holds_real :
    rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale.HoldsForAllExponents .real := by
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  replace hc : env "mn" = -env "n" ∧ env "mn2" = 2 * env "mn" := by
    simpa [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  filter_upwards [hF] with x h
  simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale, rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting,
    DefinedWithPowers, evalWithPowers, PowerExtension.real] at h
  have hxy := ((InterpretationLaws.realWithHeads HeadInterpretation.none).alg.mul_int x (env "mn") 2 h.2.1.1).2
  change x ^ (env "mn" * (2 : ℝ)) = (x ^ env "mn") ^ (2 : ℤ) at hxy
  have hneg : x ^ env "mn" = (x ^ env "n")⁻¹ := by
    rw [hc.1]
    have h' := ((InterpretationLaws.realWithHeads HeadInterpretation.none).alg.mul_int x (env "n") (-1) h.1.2.1).2
    change x ^ (env "n" * ((-1 : ℤ) : ℝ)) = (x ^ env "n") ^ (-1 : ℤ) at h'
    simpa using h'
  have hsq : x ^ env "mn2" = ((x ^ env "n")⁻¹)^2 := by rw [hc.2, mul_comm (2 : ℝ), hxy, hneg, zpow_ofNat]
  rw [hneg, hsq] at h
  have hny := (PowerAlgebraLaws.real.ne_zero x (env "n") h.1.2.1)
  have hh := reciprocal_at hny h.2.2
  simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithPositiveSquareScale,
    rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, hneg, hsq, h.1]
  refine ⟨⟨.inl (sq_pos_of_ne_zero hny), hh.1⟩, .inl ?_⟩
  simpa [PowerExtension.real] using hh.2

end OSR.Rubi
