module
public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRule043NegativeExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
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
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem cpow_re_pos_of_small_order {v n : ℂ} (hv : v ≠ 0) (hi : n.im = 0)
    (hn : 0 < n.re) (hn' : 2 * n.re < 1) : 0 < (v ^ n).re := by
  have hc : ((n.re : ℝ) : ℂ) = n := Complex.ext rfl (by simpa using hi.symm)
  rw [Complex.cpow_def_of_ne_zero hv, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [← hc, Complex.im_mul_ofReal, Complex.log_im]
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg v
  have h2 := Complex.arg_le_pi v
  constructor <;> nlinarith [mul_lt_mul_of_pos_right h1 hn, mul_le_mul_of_nonneg_right h2 hn.le,
    mul_lt_mul_of_pos_right hn' hπ]

private abbrev positiveSlope : Condition := .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)
private abbrev smallOrder : Condition := .gt (.int 1) (.app2 .mul (.int 2) (.var "n"))

/-- For a positive slope and `0<n<1/2`, the Gauss argument avoids the cut throughout the source. -/
def rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder : CalculusRule :=
  { rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts with
    id := rubi01_01_03_01Rule043BinomialPowerClosedForm.id ++ "OnSmallComplexOrder"
    conditions := rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts.conditions ++
      [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
        .gt (.var "n") (.int 0), .gt (.int 1) (.app2 .mul (.int 2) (.var "n"))]
    offCutComplex := []
    offCutReal := [] }

noncomputable def rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.heads :=
  rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts.heads

theorem rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder_holds_complex :
    rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  let A := PowerAlgebraLaws.complex_with_heads E
  let H := Hypergeometric2F1DerivativeLaws.complex (l := rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.heads) (by simp [rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.heads, rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts.heads]) hE
  have hOld : ∀ c ∈ rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  have hSlope := hcs positiveSlope (List.mem_append_right _ (by simp))
  have hOrder := hcs (.gt (.var "n") (.int 0)) (List.mem_append_right _ (by simp))
  have hSmall := hcs smallOrder (List.mem_append_right _ (by simp))
  refine rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts_at_point K A H env hOld t hF (hF.mono fun v hv e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  change _ ∧ _ at hv
  have hvPow : (PowerExtension.complexWithHeads E).powDefined v (env "n") := by
    simpa [rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder,
      rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts,
      rubi01_01_03_01Rule043BinomialPowerClosedForm, DefinedWithPowers, evalWithPowers] using hv.1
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
theorem rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then ((1 / 3 : ℝ) : ℂ) else if k = "p" then -1 else 1
    (∀ c ∈ rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder.body := by
  norm_num [rubi01_01_03_01Rule043BinomialPowerClosedFormOnSmallComplexOrder, rubi01_01_03_01Rule043BinomialPowerClosedFormAwayFromBranchCuts, rubi01_01_03_01Rule043BinomialPowerClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.mem_slitPlane_iff]

end OSR.Rubi
