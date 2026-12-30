module

public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsOfQuadraticAffineReductionsAtWrittenDivisors
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Lower an affine three-halves pole without the affine determinant

Write `A = c + d*x`, `B = e + f*x`, and `Q = a + b*x²`. Set `H` to
`1/(√A * √B * √Q)`. The original integrand is `H/B` on its domain, by
one integer shift of the three-halves power. The derivative of
`(-2/f)*H` equals `H/B + (H/f)*(d/A + 2*b*x/Q)`; the residual cancels
the second term. The source domain supplies the nonzero roots and
radicands, including on complex charts. The sole coefficient divisor
`f` is already nonzero on the source pattern.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace ThreeHalvesPoleReduction

def affine (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

/-- The quadratic factor under the third root. -/
def quadratic : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))

def reciprocal (t : Expr) : Expr := .pow t (.int (-1))

def root (t : Expr) : Expr := .app2 .root t (.int 2)

/-- The square-root product, with the affine three-halves exponent lowered. -/
def reciprocalRoots : Expr :=
  reciprocal (.app2 .mul (.app2 .mul (root (affine "c" "d")) (root (affine "e" "f"))) (root quadratic))

/-- Twice the two logarithmic derivatives other than the lowered pole. -/
def slope : Expr := .app2 .add
  (.app2 .mul (.var "d") (reciprocal (affine "c" "d")))
  (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (reciprocal quadratic))

end ThreeHalvesPoleReduction

open ThreeHalvesPoleReduction

/-- Differentiate the product of three reciprocal square roots, then subtract the two other slope terms. -/
def rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves : CalculusRule :=
  {rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted with
    id := rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted.id ++ "ByLoweringThreeHalves"
    result := .app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (reciprocal (.var "f"))) reciprocalRoots) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (reciprocal (.var "f"))) reciprocalRoots) slope)]
    conditions := [.ne (.var "f") (.int 0)] }

private theorem three_halves_pole_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.conditions rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.body
      rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.result rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves,
    rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted,
    rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion,
    affine, quadratic, reciprocal, root, reciprocalRoots, ThreeHalvesPoleReduction.slope,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨hA, hp⟩, hQ⟩, hprod⟩ := hF
  replace hp := hp.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hB := L.root_of_half _ _ 2 hp (by push_cast; ring)
  have hp' := L.pow_eq_of_half_integer_exponent (v := e + f * x) (e := 3 * 2⁻¹)
    (r := I.root (e + f * x) 2 * (e + f * x)) 1 hp (by push_cast; ring) (by simp)
  have hRA := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  have hRQ := (mul_ne_zero_iff.mp hprod).2
  have hB0 := L.pow.ne_zero _ _ hp
  have hRB := L.root_ne_zero hB hB0
  have hA0 := L.ne_zero_of_root_ne_zero hA hRA
  have hQ0 := L.ne_zero_of_root_ne_zero hQ hRQ
  have hroots := mul_ne_zero (mul_ne_zero hRA hRB) hRQ
  simp only [hp'.2, hc, hA, hB, hQ, hA0, hB0, hQ0, hroots,
    true_and, and_self, not_false_eq_true, implies_true]
  generalize c + d * x = u at *
  generalize e + f * x = v at *
  generalize a + b * x ^ 2 = w at *
  field_simp [hc, hA0, hB0, hQ0, hRA, hRB, hRQ]
  ring

/-- Lowering applies at every real point of the written source domain. -/
theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves_holds_real : rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.HoldsForAllExponents .real :=
  three_halves_pole_reduction InterpretationLaws.real

/-- The integer shift also preserves the complex principal values. -/
theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves_holds_complex : rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrintedByLoweringThreeHalves.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| three_halves_pole_reduction InterpretationLaws.complex

end OSR.Rubi
