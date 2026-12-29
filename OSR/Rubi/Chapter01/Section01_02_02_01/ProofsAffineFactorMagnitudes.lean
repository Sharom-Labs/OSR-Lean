module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules003To011WithFunctionFactor
import OSR.Toolkit.AssumedExpansions
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! Preserve the sign of the first factor's original power while splitting the positive product. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Y" => Expr.pow (Expr.var "x") (Expr.var "n")
local notation "U" => Expr.app2 BinaryOperation.add (Expr.var "d")
  (Expr.app2 BinaryOperation.mul (Expr.var "e") Y)
local notation "V" => Expr.app2 BinaryOperation.add
  (Expr.app2 BinaryOperation.mul (Expr.var "a") (Expr.pow (Expr.var "d") (Expr.int (-1))))
  (Expr.app2 BinaryOperation.mul (Expr.app2 BinaryOperation.mul (Expr.var "c") (Expr.pow (Expr.var "e") (Expr.int (-1)))) Y)

abbrev affineMagnitudeConditions : List Condition :=
  [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
   .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
     (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
     (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
   .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .nint (.var "p")]

abbrev affineMagnitudeResidual (W : Expr) : Expr :=
  .app2 .mul (.app2 .mul W (.pow U (.var "q")))
    (.app2 .mul (.pow (.app1 .abs U) (.var "p")) (.pow (.app1 .abs V) (.var "p")))

private abbrev affineMagnitudeSource (W : Expr) : Expr :=
  .app2 .mul (.app2 .mul W (.pow U (.var "q")))
    (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") Y))
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))

private theorem real_affine_magnitudes (E : HeadInterpretation ℝ) (W : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" affineMagnitudeConditions (affineMagnitudeSource W) (.var "I1") [("I1", affineMagnitudeResidual W)] := by
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  let L := InterpretationLaws.realWithHeads E
  have hc' : env "n2" = 2 * env "n" ∧ env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" +
      env "a" * env "e" ^ 2 = 0 ∧ env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ ¬ ∃ j : ℤ, env "p" = j := by
    simpa [affineMagnitudeConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      L.pow.pow_two, FieldInterpretation.toInt?_eq] using hc
  obtain ⟨hn, hrel, hd, he, hp⟩ := hc'
  filter_upwards [hF] with x h
  have hy : RealPowerIsDefined x (env "n") := by
    simpa [DefinedWithPowers, evalWithPowers, pow_defined_iff_real] using h.1.2.1.2.2
  have hx2 : x ^ env "n2" = (x ^ env "n") ^ (2 : ℕ) := by
    rw [hn]
    simpa [realWithHeads_pow, mul_comm] using (L.alg.mul_int x (env "n") 2 hy).2
  let y := x ^ env "n"
  let u := env "d" + env "e" * y
  let v := env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * y
  have eqQ : env "a" + env "b" * y + env "c" * x ^ env "n2" = u * v := by
    rw [hx2]
    change env "a" + env "b" * y + env "c" * y ^ (2 : ℕ) = u * v
    dsimp [u, v]
    field_simp
    linear_combination -y * hrel
  have hQ : RealPowerIsDefined (u * v) (env "p") := by
    rw [← eqQ]
    simpa [DefinedWithPowers, evalWithPowers, pow_defined_iff_real, realWithHeads_pow, y] using h.2.2
  have hpos := hQ.resolve_right (fun h => hp h.2)
  have hu := abs_pos.mpr (left_ne_zero_of_mul hpos.ne')
  have hv := abs_pos.mpr (right_ne_zero_of_mul hpos.ne')
  have habs : |u| ^ env "p" * |v| ^ env "p" = (u * v) ^ env "p" := by
    rw [← Real.mul_rpow hu.le hv.le, ← abs_mul, abs_of_pos hpos]
  have eAbs (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).fn .abs z = |z| := rfl
  have dAbs (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs z := trivial
  have hpw (z : ℝ) (hz : 0 < z) : RealPowerIsDefined z (env "p") := .inl hz
  have hW := h.1.1
  simp [DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one,
    realWithHeads_pow, pow_defined_iff_real, hW, hy, hd, he, eAbs, dAbs, show x ^ env "n" = y from rfl,
    show env "d" + env "e" * y = u from rfl,
    show env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * y = v from rfl, hpw _ hu, hpw _ hv, eqQ, habs]
  simpa [DefinedWithPowers, evalWithPowers, pow_defined_iff_real, realWithHeads_pow, u, y] using h.1.2.2

/-- Factor the positive real product by using two magnitudes, and retain the original weight. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  offCutComplex := []
  integrals := [("I1", affineMagnitudeResidual (.var "u"))]
  conditions := affineMagnitudeConditions }

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes_holds_real :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes.heads .real :=
  ⟨by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudes.heads, AllHeadsHaveMeaning], fun E _ => real_affine_magnitudes E _⟩

/-- Factor the positive real product by using two magnitudes, and retain the original weight. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  offCutComplex := []
  integrals := [("I1", affineMagnitudeResidual (.fn "u" (.args [.var "x"])))]
  conditions := affineMagnitudeConditions }

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor_holds_real :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor.heads .real :=
  ⟨by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithAffineMagnitudesFunctionFactor.heads, AllHeadsHaveMeaning], fun E _ => real_affine_magnitudes E _⟩

end OSR.Rubi
