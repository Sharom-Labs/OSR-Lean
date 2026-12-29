module
public import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRule039NegativeExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # Quadratic binomial Gauss formula at zero slope

For a nonzero quadratic coefficient, the written Gauss argument may reach
its cut even if the source powers are integral. A zero quadratic
coefficient makes that argument identically zero, without needing the
first upper parameter to terminate the Gauss series. The formula and the
source are kept verbatim, including the ordinary monomial factor and the
restriction on the bottom parameter.

The proof treats the argument condition separately from differentiation:
it specializes the existing off-cut derivative theorem after showing
that the argument has no cut points anywhere on the original source.
The instances take negative integral order in both domains.

This does not change the normalization at a zero constant coefficient:
`a` must still be nonzero because its inverse appears explicitly in the
argument. It also does not remove the powers of `c*x` or any divisors
in the monomial prefactor. In particular, the specialization is not a
regularization at `m+1=0`. The branch condition for nonzero slopes
is independent of these written parameter restrictions.

The zero argument is an ordinary point of the Gauss function, so the
proof uses the same interpretation as the nonconstant formula.

Both proofs certify argument zero wherever the source has a value,
not merely at the concrete sample. They use the same Gauss derivative
identity and differ only in the domain predicate for the Gauss head.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A zero slope fixes the Gauss argument at zero, over both ℝ and ℂ. -/
def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope : CalculusRule :=
  { rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts with
    id := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.id ++ "AtZeroSlope"
    legacyId := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.legacyId
    offCutComplex := []
    offCutReal := []
    conditions := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.conditions ++
      [.eq (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads :=
  rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.heads

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope_holds_complex :
    rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads) (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.heads]) hE
  have hOld : ∀ c ∈ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  have hZero := hcs (.eq (.var "b") (.int 0)) (List.mem_append_right _ (by simp))
  have hb : env "b" = 0 := by simpa [evalWithPowers] using hZero.2.2
  refine rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts_at_point K A H env hOld t hF (.of_forall fun v e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  simp [evalWithPowers, hb]

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope_holds_real :
    rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  let A := PowerAlgebraLaws.real_with_heads E
  let H := Hypergeometric2F1DerivativeLaws.real (l := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads) (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.heads, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.heads]) hE
  have hOld : ∀ c ∈ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers _ (PowerExtension.realWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  have hZero := hcs (.eq (.var "b") (.int 0)) (List.mem_append_right _ (by simp))
  have hb : env "b" = 0 := by simpa [evalWithPowers] using hZero.2.2
  refine rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts_at_point K A H env hOld t hF (.of_forall fun v e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  simp [evalWithPowers, hb]

/-- The nonterminating negative order `p=-1` still gives a defined primitive. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope_instance_complex :
    let env : String → ℂ := fun k => if k = "b" then 0 else if k = "p" then -1 else 1
    (∀ c ∈ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.body := by
  norm_num [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope_instance_real :
    let env : String → ℝ := fun k => if k = "b" then 0 else if k = "p" then -1 else 1
    (∀ c ∈ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope.body := by
  norm_num [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAtZeroSlope, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_neg_one, intValue?_eq_some_iff]

end OSR.Rubi
