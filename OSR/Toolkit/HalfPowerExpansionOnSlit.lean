module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.HalfPower
public import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-!
# Linear expansions in a half power

An integrand with powers of `x ^ n` may be defined where `x ^ (n/2)` is not.
On the slit of `x`, the half power exists without a test on `n`. The
linear-combination argument needs only values of the new integrands, not
logarithmic derivatives of their factors.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Restrict to the slit of `x`, so the algebra of a linear expansion can use `x ^ (n/2)`. -/
theorem InterpretationLaws.linear_combination_on_x_slit {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2)
    {cs : List Condition} {F G : Expr} {ints : List (String × Expr)}
    (hG : isLinearInIntegrals "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → DefinednessConditionsHold I P env cs →
      ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) F →
        (∀ n, P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2) →
        AllIntegrandsDefined I P (Function.update env "x" x) ints ∧
          TermIsDefined I P (assignmentWithIntegrals I P (Function.update env "x" x) env ints) G ∧
            exprValue I P (assignmentWithIntegrals I P (Function.update env "x" x) env ints) G =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F [.var "x"]) G ints := by
  refine L.linear_combination_holds_of_defined_condition hG fun env hc hv x hF => ?_
  let ρ := Function.update env "x" x
  have hparts := (definedWithPowers_undefinedOnBranchCutsOf (I := I) (P := P) (env := ρ)
    (Off := fun u => P.powDefined u (1 / 2)) (fun _ => Iff.rfl) F [.var "x"]).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  have hx : P.powDefined x (1 / 2) := by
    simpa only [ρ, evalWithPowers, Function.update_self] using
      (hparts.2 (.var "x") List.mem_cons_self).2
  have hval : exprValue I P ρ (undefinedOnBranchCutsOf F [.var "x"]) = exprValue I P ρ F := by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1,
      ← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ F).1, evalWithPowers_undefinedOnBranchCutsOf]
  rw [hval]
  refine h env hc hv x ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hparts.1) fun n => ?_
  have hd := L.root_pow x (n * 2⁻¹) (H _ _ hx (fun ⟨k, hk⟩ => one_half_ne_int k hk))
    (L.pow.ne_zero _ _ hx)
  exact ⟨hd, L.half_sq hd⟩

/-- The slit of the independent complex variable never removes an open region. -/
theorem branchCutsAreThin_x (E : HeadInterpretation ℂ) (cs : List Condition) (F : Expr) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs F [.var "x"] := by
  refine branchCutsAreThin_of_varying_bases fun _ _ t _ _ e he => ?_
  simp only [List.mem_singleton] at he
  subst e
  exact ⟨Eventually.of_forall fun _ => trivial, by
    simpa only [exprValue, Function.update_self] using HasNonzeroDerivativeNear.var t⟩

end OSR.Toolkit
