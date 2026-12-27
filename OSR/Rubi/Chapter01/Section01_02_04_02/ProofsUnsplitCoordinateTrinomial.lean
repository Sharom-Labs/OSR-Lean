module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRule004
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factor the coordinate power inside the original square root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.Toolkit.MagnitudePowerTransfer (v mul add)

namespace UnsplitCoordinateTrinomial
abbrev shift := add (v "n") (mul (.int (-1)) (v "q"))
abbrev normalized := add (add (v "a") (mul (v "b") (.pow (v "x") shift)))
  (mul (v "c") (.pow (v "x") (mul (.int 2) shift)))
abbrev factored := mul (.pow (v "x") (v "q")) normalized
end UnsplitCoordinateTrinomial
open UnsplitCoordinateTrinomial

/-- Factor `x^q` from the radicand, but do not split the square root. -/
def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot : CalculusRule :=
  { rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n"))
      (.app2 .mul (.int (-1)) (.var "q")))]
    result := v "I1"
    integrals := [("I1", mul (.pow (v "x") (v "m")) (.pow (.app2 .root factored (.int 2)) (.int (-1))))]
    offCutComplex := [] }

private theorem coordinate_trinomial_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot,
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, factored, normalized, shift, v, add, mul] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  obtain rfl : 2 * n + -1 * q = r := hc.symm
  obtain ⟨hm, ⟨⟨⟨hq, hn⟩, _⟩, hroot⟩, hInv⟩ := hF
  let N := n + -1 * q
  obtain ⟨hN, eN⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 0 N hq hn (by dsimp [N]; push_cast; ring)
  obtain ⟨h2N, e2N⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-2) 2 0 (2 * N) hq hn (by dsimp [N]; push_cast; ring)
  obtain ⟨_, eR⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 2 0 (2 * n + -1 * q) hq hn (by push_cast; ring)
  have hq0 := L.alg.ne_zero x q hq
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one, zpow_ofNat] at eN e2N eR
  have eD : P.pow x q * (a + b * P.pow x N + c * P.pow x (2 * N)) =
      a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) := by
    rw [eN, e2N, eR]
    field_simp
  rw [eD]
  refine ⟨⟨hm, ⟨⟨hq, ?_⟩, hroot⟩, hInv⟩, rfl⟩
  simpa [N] using And.intro hN h2N

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot_holds_complex :
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  coordinate_trinomial_holds .complex

/-- An odd coordinate order at `x = -1` is in the unsplit chart, not the release rule. -/
example :
    let env : String → ℂ := fun k =>
      if k = "x" then -1 else if k = "a" then -2 else if k = "c" then 0 else
        if k = "n" then 2 else if k = "r" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.conditions := by
  have hroot : ComplexFunctions.sqrt (3 : ℂ) ≠ 0 := by
    intro h
    have hs := SymbolicDerivative.FnC.sqrt_sq (3 : ℂ)
    rw [h] at hs
    norm_num at hs
  have hhalf : ∀ z : ℤ, (1 / 2 : ℂ) ≠ (z : ℂ) := by
    intro z h
    have hr := congrArg Complex.re h
    norm_num [Complex.div_re] at hr
    exact (show (1 / 2 : ℝ) ≠ (z : ℝ) by
      intro hz
      have hh : (2 : ℝ) * z = 1 := by linarith
      exact (by omega : 2 * z ≠ 1) (by exact_mod_cast hh)) hr
  norm_num [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingUnsplitRoot,
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.cpow_natCast, intValue?_eq_some_iff, hroot, hhalf]
  refine ⟨⟨⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩, ⟨3, by norm_num⟩⟩,
    ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩⟩

end OSR.Rubi
