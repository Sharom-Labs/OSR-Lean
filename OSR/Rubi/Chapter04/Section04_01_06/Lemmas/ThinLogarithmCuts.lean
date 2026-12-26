module

public import OSR.HeadSemantics
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocallyConstantSums

@[expose] public section
noncomputable section

/-! # Section 4.1.6: the branch cut of `ln(a + b cos θ + c sin θ)` is thin. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The branch cut of `ln(a + b cos θ + c sin θ)` is thin. -/
theorem Section04_01_06.branchCutsAreThin_ln_cosine_add_sine {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} (hb : .ne (.var "b") (.int 0) ∈ cs) (he : .ne (.var "e") (.int 0) ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))] :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have b0 : env "b" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ hb
    have e0 : env "e" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ he
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨.of_forall fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), ?_⟩
    have h := hasNonzeroDerivativeNear_cosine_add_sine (E := E) (b := env "a") (a := env "b") (c := env "c") (d := env "d") (t := t) (.inl b0) e0
    refine h.congr (fun v => ?_)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp [exprValue]

end

end OSR.Rubi
