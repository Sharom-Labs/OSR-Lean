module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsAtRepeatedEulerRoots
import OSR.Toolkit.ConstantPrimitive

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev eulerZero (s : String) : Condition := .eq (.var s) (.int 0)
/-- If the affine slope vanishes and the radical contributes a constant,
use `x` times the source. Keep all literal source definedness tests. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource : CalculusRule :=
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted with
    id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource"
    shape := .antideriv
    conditions := [eulerZero "e", .or (eulerZero "f") (eulerZero "b"),
      .or (eulerZero "f") (eulerZero "c")]
    integrals := []
    substs := []
    result := .app2 .mul (.var "x")
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.body }

local notation "stationaryEuler" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource

private theorem stationary_euler_source {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (e0 : env "e" = 0)
    (h : env "f" = 0 ∨ env "b" = 0 ∧ env "c" = 0) (x y : 𝕜) :
    evalWithPowers I P (Function.update env "x" x) (stationaryEuler).body =
      evalWithPowers I P (Function.update env "x" y) (stationaryEuler).body := by
  rcases h with f0 | ⟨b0, c0⟩ <;>
    simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      evalWithPowers, Function.update, e0, *]

def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource.heads : List HeadSemantics := []

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource_holds_real :
    (stationaryEuler).HoldsForAllExponentsWithHeads rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource.heads], ?_⟩
  intro E _
  apply holds_constant_body_primitive (r := stationaryEuler) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc
    have h0 := hc (eulerZero "e") (List.mem_cons_self ..)
    have hb := hc (.or (eulerZero "f") (eulerZero "b")) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd := hc (.or (eulerZero "f") (eulerZero "c")) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have hz (s : String) (h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env (eulerZero s)) : env s = 0 := by
      simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h.2.2
    exact stationary_euler_source _ _ env (hz _ h0) (or_and_left.mpr ⟨hb.imp (hz _) (hz _), hd.imp (hz _) (hz _)⟩)
  · intro env v
    rfl

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource_holds_complex :
    (stationaryEuler).HoldsForAllExponentsWithHeads rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource.heads], ?_⟩
  intro E _
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, ?_⟩
  apply holds_constant_body_primitive (r := stationaryEuler) rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc
    have h0 := hc (eulerZero "e") (List.mem_cons_self ..)
    have hb := hc (.or (eulerZero "f") (eulerZero "b")) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd := hc (.or (eulerZero "f") (eulerZero "c")) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have hz (s : String) (h : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env (eulerZero s)) : env s = 0 := by
      simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using h.2.2
    exact stationary_euler_source _ _ env (hz _ h0) (or_and_left.mpr ⟨hb.imp (hz _) (hz _), hd.imp (hz _) (hz _)⟩)
  · intro env v
    rfl

end OSR.Rubi
