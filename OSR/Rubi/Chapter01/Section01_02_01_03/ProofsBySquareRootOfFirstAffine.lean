module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfTrinomialReductionsAtProportionalLinears
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # A nonconstant square-root coordinate for three radical factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace FirstAffineRoot

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (a : Expr) := a.pow (z (-1))
abbrev root (a : Expr) := Expr.app2 .root a (z 2)
abbrev linear (d e : String) (X : Expr) := add (v d) (mul (v e) X)
abbrev quad (X : Expr) := add (add (v "a") (mul (v "b") X)) (mul (v "c") (X.pow (z 2)))
abbrev coordinate := root (linear "d" "e" (v "x"))
abbrev pullback := mul (add ((v "x").pow (z 2)) (mul (z (-1)) (v "d"))) (inv (v "e"))
abbrev pulledBackWeight := inv (mul (root (linear "f" "g" pullback)) (root (quad pullback)))

end FirstAffineRoot

open FirstAffineRoot

/-- Take the square root of the first affine factor rather than the quotient
    of the two roots. The affine slope keeps this coordinate nonconstant. -/
def rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot : CalculusRule :=
  { rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted with
    id := rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution.id ++ "ByAffineSquareRoot"
    conditions := [.ne (v "e") (z 0)]
    result := mul (mul (z 2) (inv (v "e"))) (v "I1")
    integrals := [("I1", pulledBackWeight)]
    substs := [("I1", coordinate)] }

theorem rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot_holds_real : rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, CalculusRule.HoldsOffAllCuts]
  let L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t ht => ?_
  let A (u : ℝ) := env "d" + env "e" * u
  let N (u : ℝ) := env "f" + env "g" * u
  let Q (u : ℝ) := env "a" + env "b" * u + env "c" * u^2
  have he : env "e" ≠ 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  refine ⟨2 * (env "e")⁻¹, fun u => env "e" * (2 * √(A u))⁻¹, ?_⟩
  filter_upwards [ht] with u hu
  have h : ¬ (√(A u) * √(N u)) * √(Q u) = 0 := by
    have hd := hu.1
    read_rule at hd
    simpa [A, N, Q, real_root_two] using hd.2
  have hA := Real.sqrt_ne_zero'.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hN := Real.sqrt_ne_zero'.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hQ := Real.sqrt_ne_zero'.1 (right_ne_zero_of_mul h)
  have hD : HasStrictDerivAt A (env "e") u := by
    simpa [A] using (((hasStrictDerivAt_id u).const_mul (env "e")).const_add (env "d"))
  have hS : HasStrictDerivAt (fun y => √(A y)) (env "e" * (2 * √(A u))⁻¹) u :=
    ((Real.hasStrictDerivAt_sqrt hA.ne').comp u hD).congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hInv : (√(A u)^2 + -1 * env "d") * (env "e")⁻¹ = u := by
    rw [Real.sq_sqrt hA.le]
    dsimp [A]
    field_simp
    ring
  have hJ : env "e" * (2 * √(A u))⁻¹ ≠ 0 :=
    mul_ne_zero he (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hA).ne'))
  simp only [coordinate, pulledBackWeight, pullback, inv, root, linear, quad, mul, add, z, v]
  read_rule
  have hInv' : (√(env "d" + env "e" * u)^2 + -1 * env "d") * (env "e")⁻¹ = u := hInv
  simp only [real_root_two, real_root_defined_two, hInv', he, true_and, and_true, one_mul,
    not_false_eq_true]
  refine ⟨⟨hA.le, hS, hJ⟩, ⟨⟨hN.le, hQ.le⟩, mul_ne_zero (Real.sqrt_pos.2 hN).ne' (Real.sqrt_pos.2 hQ).ne'⟩, ?_⟩
  change (√(A u) * √(N u) * √(Q u))⁻¹ = 2 * (env "e")⁻¹ *
    ((√(N u) * √(Q u))⁻¹ * (env "e" * (2 * √(A u))⁻¹))
  field_simp [he, (Real.sqrt_pos.2 hA).ne', (Real.sqrt_pos.2 hN).ne', (Real.sqrt_pos.2 hQ).ne']

theorem rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot] .real := by
  let env : String → ℝ := fun _ => 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · norm_num [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, CoverageReading.real, ConditionHoldsWithPowers, env,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads]
  · have hN : ContinuousAt (fun u : ℝ => 1 + u) 0 := by fun_prop
    have hQ : ContinuousAt (fun u : ℝ => 1 + u + u ^ 2) 0 := by fun_prop
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < 1 + (0 : ℝ) by norm_num)),
      hQ.eventually (lt_mem_nhds (show 0 < 1 + (0 : ℝ) + 0 ^ 2 by norm_num))] with u hN hQ
    norm_num [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, CoverageReading.real, env, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Expr.closed, Function.update, intValue?_eq_some_iff, hN.le, hQ.le, hN.ne', (Real.sqrt_pos.2 hN).ne',
      (Real.sqrt_pos.2 hQ).ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot, by simp, ?_, ht.2⟩
    intro c hc
    apply ht.1 c
    simp only [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionByAffineSquareRoot, List.mem_singleton] at hc
    subst c
    simp [rubi01_02_01_03Rule103OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted]

end OSR.Rubi
