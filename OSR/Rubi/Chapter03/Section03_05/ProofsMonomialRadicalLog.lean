module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Replace a monomial square root by an absolute value -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Extract the constant square root; the sign of `x` is retained by `|x|`. -/
def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical : CalculusRule :=
  { rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated with
    id := "integration.rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical"
    integrals := [("I1", .app2 .mul (.fn "v" (.args [.var "x"]))
      (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.app2 .mul (.app2 .root (.var "u2") (.int 2)) (.app1 .abs (.var "x")))))))]
    description := "Replace the real square root of u2 x² by √u2 |x|"
    conditions := [.eq (.var "u0") (.int 0), .eq (.var "u1") (.int 0), .ge (.var "u2") (.int 0)] }

/-- The rule uses no registered operator heads. -/
noncomputable def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical.heads : List HeadSemantics := []

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical_holds_real :
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical.HoldsForAllExponentsWithHeads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical,
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated] at hc hd ⊢
  have h0 := hc (.eq (.var "u0") (.int 0)) (by simp)
  have h1 := hc (.eq (.var "u1") (.int 0)) (by simp)
  have h2 := hc (.ge (.var "u2") (.int 0)) (by simp)
  read_rule at h0 h1 h2 hd ⊢
  simp only [h0, h1, zero_mul, add_zero, zero_add] at hd ⊢
  have hr : Real.sqrt (env "u2" * t ^ 2) = Real.sqrt (env "u2") * |t| := by
    rw [Real.sqrt_mul' _ (sq_nonneg t), Real.sqrt_sq_eq_abs]
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    Real.rpow_two] at h2 hd ⊢
  rw [← hr]
  exact ⟨⟨hd.1, ⟨⟨hd.2.1.2.1, h2.elim le_of_lt (fun h => le_of_eq h.symm)⟩, trivial⟩, hd.2.2⟩, rfl⟩

/-- With the free weight `v(x) = x`, the integrand is `x log(1 + |x|)` near `-1`. -/
theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical_instance :
    let env : String → ℝ := fun s => if s = "u0" ∨ s = "u1" ∨ s = "e" then 0 else 1
    let E := { FieldInterpretation.real.ext with fn := fun _ vs => vs.headD 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x : ℝ in 𝓝 (-1), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  simp only [rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedMonomialRadical,
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated]
  refine ⟨?_, .of_forall fun x => ?_⟩
  · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · norm_num [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Function.update, Real.rpow_natCast]
    exact ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), sq_nonneg x⟩, by positivity⟩

end OSR.Rubi
