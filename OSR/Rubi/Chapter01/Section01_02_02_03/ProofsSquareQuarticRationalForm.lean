module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsSquareQuarticAbsoluteValue
public import OSR.Toolkit.MagnitudePowerTransfer
import Mathlib.Analysis.Complex.OpenMapping
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rational integrands for square quartics on the complex square-root domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace SquareQuarticRationalForm
open OSR.Toolkit.MagnitudePowerTransfer in
abbrev radicand : Expr := add (add (v "a") (mul (v "b") (.pow (v "x") (.int 2))))
    (mul (v "c") (.pow (v "x") (.int 4)))
open OSR.Toolkit.MagnitudePowerTransfer in
abbrev denominator : Expr := add (v "d") (mul (v "e") (.pow (v "x") (.int 2)))
end SquareQuarticRationalForm
open SquareQuarticRationalForm OSR.Toolkit.MagnitudePowerTransfer

/-- RUBI 4.17.3.0 1.2.2.3 #66: divide out the polynomial square root, keeping the local branch. -/
def rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm : CalculusRule := {
  rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion with
  id := "integration.rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm"
  conditions := [squareQuarticDiscriminant, .ne (v "c") (.int 0)]
  result := mul (mul (.app2 .root radicand (.int 2)) (inv squareQuarticShift)) (v "I1")
  integrals := [("I1", mul squareQuarticShift (inv denominator))]
  description := "Rubi 4.17.3.0 1.2.2.3 #66, rational integrand on each complex root branch"
}

/-- The expansion uses only arithmetic and the square root. -/
def rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm_holds_complex :
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm.HoldsForAllExponentsWithHeads
      rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm,
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion, squareQuarticDiscriminant,
    squareQuarticShift, radicand, denominator] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hdisc, hc⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  let V : ℂ → ℂ := fun z => z ^ 2 + b * (2 * c)⁻¹
  let W : ℂ → ℂ := fun z => a + b * z ^ 2 + c * z ^ 4
  have hfac (z : ℂ) : W z = c * V z ^ 2 := by
    dsimp [W, V]
    field_simp
    linear_combination -hdisc
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have hw : ContinuousAt W t := by dsimp [W]; fun_prop
  have hv : ContinuousAt V t := by dsimp [V]; fun_prop
  have hAna : AnalyticOnNhd ℂ W Set.univ := by
    intro z _
    dsimp [W]
    fun_prop
  have hOpen : IsOpenMap W := hAna.is_constant_or_isOpenMap.resolve_left (by
    rintro ⟨k, hk⟩
    apply hc
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    norm_num [W] at h0 h1 h2
    linear_combination (h2 - 4 * h1 + 3 * h0) / 12)
  have wt : W t ≠ 0 := by
    intro h0
    have hh : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane ∨ z = 0 := by
      have hm : Filter.map W (𝓝 t) = 𝓝 (0 : ℂ) := (hOpen.map_nhds_eq hw).trans (congrArg nhds h0)
      rw [← hm]
      exact hF.mono fun _ h => h.1.2
    have hr : ∀ᶠ y : ℝ in 𝓝 0, (y : ℂ) ∈ Complex.slitPlane ∨ (y : ℂ) = 0 :=
      Complex.continuous_ofReal.continuousAt.eventually (by rwa [Complex.ofReal_zero])
    obtain ⟨y, hy, hy'⟩ := ((frequently_lt_nhds (0 : ℝ)).and_eventually hr).exists
    exact hy'.elim (fun h => hy.not_gt (Complex.ofReal_mem_slitPlane.mp h))
      (fun h => hy.ne (Complex.ofReal_eq_zero.mp h))
  have hv0 : ∀ᶠ z in 𝓝 t, V z ≠ 0 := hv.eventually_ne (fun h => wt (by simp [hfac, h]))
  have ht : I.rootDefined (W t) 2 := hF.self_of_nhds.1
  have dw : HasDerivAt W (b * (2 * t) + c * (4 * t ^ 3)) t := by
    dsimp [W]
    convert ((hasDerivAt_const t a).fun_add (((hasDerivAt_id t).pow 2).const_mul b)).fun_add
      (((hasDerivAt_id t).pow 4).const_mul c) using 1 <;> simp [id]
  have hk : ContinuousAt (fun z => I.root (W z) 2 * (V z)⁻¹) t :=
    (L.hasDerivAt_root_comp dw ht wt).1.continuousAt.mul (hv.inv₀ hv0.self_of_nhds)
  have hsq : ∀ᶠ z in 𝓝 t, (I.root (W z) 2 * (V z)⁻¹) ^ 2 = c := by
    filter_upwards [hF, hv0] with z hz vz
    rw [mul_pow, L.root_sq _ (show I.rootDefined (W z) 2 from hz.1), hfac, inv_pow,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 vz), mul_one]
  refine ⟨I.root (W t) 2 * (V t)⁻¹, ?_⟩
  filter_upwards [eventually_const_of_sq hk hc hsq, hv0] with z hz vz Fz
  refine ⟨⟨mul_ne_zero two_ne_zero hc, Fz.2⟩, ⟨Fz.1, mul_ne_zero two_ne_zero hc, vz⟩, hz, ?_⟩
  rw [← hz]
  change I.root (W z) 2 * (V z)⁻¹ * (V z * (d + e * z ^ 2)⁻¹) = _
  rw [mul_assoc, ← mul_assoc ((V z)⁻¹), inv_mul_cancel₀ vz, one_mul]

/-- The complex rule includes b c < 0 even when the discriminant vanishes. -/
private theorem square_quartic_rational_form_applies_complex :
    let env : String → ℂ := fun k => if k = "b" then -2 else if k = "d" then -1
      else if k = "x" then 0 else 1
    let r := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm
    AllConditionsHold .complex .complex env r.conditions ∧
      TermIsDefined .complex .complex env r.body := by
  norm_num [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionRationalForm,
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion, squareQuarticDiscriminant,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
