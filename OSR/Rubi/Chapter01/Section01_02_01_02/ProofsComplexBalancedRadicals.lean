module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Factor the quadratic when the coefficient used to normalize the new root is nonzero. -/
def rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting with
    id := "integration.rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingNondegenerate"
    conditions := rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.conditions ++ [.ne (.var "b") (.int 0)]
    description := "Factor the quadratic with a nonzero linear coefficient" }

/-- Instance: `b = d = e = 1`, `c = -1`, `m = 1/2`, at `x = 1/2`. -/
theorem rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingNondegenerate_holds_complex :
    rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingNondegenerate,
    rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting, assignmentWithIntegrals,
    AllIntegrandsDefined, List.cons_append, List.nil_append] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hcs hF ⊢
  casesm* _ ∧ _
  have hc : I.lt c 0 := by assumption
  have cn := (N.root_of_pos _ (N.lt_neg _ hc)).2
  have c0 : c ≠ 0 := fun h => cn (by simp [h])
  have b0 : b ≠ 0 := by assumption
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, b = q := by assumption
  have bR : (q : ℝ) ≠ 0 := by exact_mod_cast b0
  have bpos : I.lt 0 ((q : ℂ) ^ 2) := by
    change FieldInterpretation.complex.lt 0 _
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_pow, complex_lt_iff]
    exact ⟨Complex.zero_im, Complex.ofReal_im _, sq_pos_of_ne_zero bR⟩
  have halfPos := N.lt_inv _ (N.lt_nat 2 two_ne_zero)
  let a := (q : ℂ) ^ 2 * (-c)⁻¹ * (2 : ℂ)⁻¹
  have aPos : I.lt 0 a := N.lt_mul _ _ (N.lt_mul _ _ bpos (N.lt_inv _ (N.lt_neg _ hc))) halfPos
  have w : I.rootDefined ((q : ℂ) * t + c * t ^ 2) 2 := by assumption
  have w0 : I.root ((q : ℂ) * t + c * t ^ 2) 2 ≠ 0 := by assumption
  have fac : (q : ℂ) * t * (1 + c * (q : ℂ)⁻¹ * t) = (q : ℂ) * t + c * t ^ 2 := by
    field_simp
  have bal : (q : ℂ) * t * (2 : ℂ)⁻¹ + (1 + c * (q : ℂ)⁻¹ * t) * a = 2 * a * (2 : ℂ)⁻¹ := by
    dsimp [a]
    field_simp <;> ring
  have h := N.root_mul_of_positive_weighted_sum _ _ _ _ aPos halfPos bal
  have wd := fac ▸ w
  have he := h.2 wd
  rw [fac] at he
  obtain ⟨hu, hv⟩ := h.1.mp wd
  rw [he]
  refine ⟨?_, rfl⟩
  have hn : I.root ((q : ℂ) * t) 2 * I.root (1 + c * (q : ℂ)⁻¹ * t) 2 ≠ 0 := he ▸ w0
  repeat' first | assumption | trivial | apply And.intro

end OSR.Rubi
