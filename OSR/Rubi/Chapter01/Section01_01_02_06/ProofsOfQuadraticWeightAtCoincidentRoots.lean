module

public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Distribute a polynomial weight without dividing by an affine determinant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- At `p = -2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_real :
    ¬ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℝ := fun k => if k = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    subst i; rfl
  · real_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, _⟩
    real_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h0.ne', h1.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `p = -2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_not_holds_complex :
    ¬ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction
  let env : String → ℂ := fun k => if k = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    subst i; rfl
  · complex_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, _⟩
    complex_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1]
  · intro Φ
    complex_defined [r, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

def quadraticWeightSquareX : Expr := .pow (.var "x") (.int 2)

def quadraticWeightWithoutLastBinomial : Expr :=
  .app2 .mul
    (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m"))
      (.pow (BinomialOrderSplitting.binomial "a" "b" quadraticWeightSquareX) (.var "p")))
    (.pow (BinomialOrderSplitting.binomial "c" "d" quadraticWeightSquareX) (.var "q"))

/-- Distribute `e + f x²`, keeping each source power unchanged. -/
def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight : CalculusRule :=
  {rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
    id := rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "ByDistributingTheWeight"
    result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.var "f") (.var "I2"))
    integrals := [("I1", quadraticWeightWithoutLastBinomial), ("I2", .app2 .mul quadraticWeightWithoutLastBinomial quadraticWeightSquareX)] }

private theorem distribute_weight {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.conditions rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.body rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.integrals := by
  apply reductionHoldsForAllExponents_of_linear (by decide)
  intro env _ v h
  let ρ := Function.update env "x" v
  have hW : DefinedWithPowers I P ρ quadraticWeightWithoutLastBinomial := h.1
  have hX : DefinedWithPowers I P ρ quadraticWeightSquareX := h.2.2.2
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hW
    · exact ⟨hW, hX⟩
  · intro w hw
    have w1 := hw _ (List.mem_cons_self ..)
    have w2 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight, DefinedWithPowers], ?_⟩
    simp only [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight, evalWithPowers, assignmentWithConstantIntegralValues, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, show "e" ≠ "I1" by decide, show "e" ≠ "I2" by decide,
      show "f" ≠ "I1" by decide, show "f" ≠ "I2" by decide, ite_false, ite_true, true_or, or_true]
    rw [w1, w2]
    change env "e" * evalWithPowers I P ρ quadraticWeightWithoutLastBinomial +
      env "f" * (evalWithPowers I P ρ quadraticWeightWithoutLastBinomial * evalWithPowers I P ρ quadraticWeightSquareX) =
      evalWithPowers I P ρ quadraticWeightWithoutLastBinomial * (env "e" + env "f" * evalWithPowers I P ρ quadraticWeightSquareX)
    ring

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight_holds_real : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.HoldsForAllExponents .real :=
  distribute_weight FieldInterpretation.real PowerExtension.real

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight_holds_complex : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByDistributingTheWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  distribute_weight FieldInterpretation.complex PowerExtension.complex

end OSR.Rubi
