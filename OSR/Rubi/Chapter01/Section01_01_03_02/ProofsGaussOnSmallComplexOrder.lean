module
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRule103NegativeExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialHypergeometric
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # A complex Gauss chart for small real monomial orders

The derivative proof for the unchanged formula uses the complement of the
Gauss argument, `1 + (b/a) x^n`.  For `0 < n < 1/2`, the principal argument
of `x^n` lies strictly between `-π/2` and `π/2`.  Hence if `b/a` is positive
real, this complement lies in the open right half-plane, not merely off
its branch cut.  This is a whole-source statement: there are no additional
point exclusions in the rule.

The bound pertains to the written power of the coordinate, not to the
order of the binomial.  In particular the binomial may have negative
integral order, so the Gauss series need not terminate.  The original
bottom-parameter constraint remains; the right half-plane estimate does
not regularize a singular Gauss parameter.

A constant binomial and terminating series can also avoid the cut for
other reasons; this variant concerns the genuinely varying Gauss argument.
The instance takes a negative binomial order to exercise that case.
The monomial weight does not change the Gauss argument. In particular,
it is the order `n`, not the exponent of the monomial weight, whose
size controls the argument of `x^n` throughout the complex slit.
The weight's order still appears in the unchanged lower parameter.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private abbrev positiveSlope : Condition := .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)
private abbrev smallOrder : Condition := .gt (.int 1) (.app2 .mul (.int 2) (.var "n"))

/-- For a positive slope and `0<n<1/2`, the Gauss argument avoids the cut throughout the source. -/
def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder : CalculusRule :=
  { rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts with
    id := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm.id ++ "OnSmallComplexOrder"
    legacyId := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.legacyId
    offCutComplex := []
    offCutReal := []
    conditions := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.conditions ++
      [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
        .gt (.var "n") (.int 0), .gt (.int 1) (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.heads :=
  rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads

theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder_holds_complex :
    rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.heads) (by simp [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.heads, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.heads]) hE
  have hOld : ∀ c ∈ rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  have hSlope := hcs positiveSlope (List.mem_append_right _ (by simp))
  have hOrder := hcs (.gt (.var "n") (.int 0)) (List.mem_append_right _ (by simp))
  have hSmall := hcs smallOrder (List.mem_append_right _ (by simp))
  refine rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts_at_point K A H env hOld t hF (hF.mono fun v hv e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  change _ ∧ _ at hv
  have hvPow : (PowerExtension.complexWithHeads E).powDefined v (env "n") := by
    simpa [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder,
      rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts,
      rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm, DefinedWithPowers, evalWithPowers] using hv.2.1
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, FieldInterpretation.complex] at hSlope hOrder hSmall
  simp only [evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"), Int.cast_neg, Int.cast_one, K.pow_neg_one, sub_sub_cancel]
  change 1 + env "b" * (v ^ env "n") * (env "a")⁻¹ ∈ Complex.slitPlane
  have hnr : 0 < (env "n").re := hOrder.2.2
  have hni : (env "n").im = 0 := hOrder.2.1
  have hbnd : (2 * env "n").re < (1 : ℂ).re := hSmall.2.2
  simp [Complex.mul_re] at hbnd
  have hpos := cpow_re_pos_of_small_order (K.ne_zero _ _ hvPow) hni hnr hbnd
  have hs : 0 < (env "b" * (env "a")⁻¹).re := hSlope.2.2.2
  have hsi : (env "b" * (env "a")⁻¹).im = 0 := hSlope.2.2.1
  rw [show env "b" * v ^ env "n" * (env "a")⁻¹ = (env "b" * (env "a")⁻¹) * v ^ env "n" by ring]
  apply Complex.mem_slitPlane_iff.mpr
  apply Or.inl
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, hsi, zero_mul, sub_zero]
  simpa only [Complex.mul_re] using add_pos zero_lt_one (mul_pos hs hpos)

/-- Negative order `p=-1` is allowed on the whole source slit when `n=1/3`. -/
theorem rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then ((1 / 3 : ℝ) : ℂ) else if k = "p" then -1 else if k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder.body := by
  norm_num [rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormOnSmallComplexOrder, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule103XPowerTimesBinomialPowerClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.mem_slitPlane_iff]

end OSR.Rubi
