module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionDomain

/-! # Section 1.1.3.3: the quartic substitution without splitting complex roots -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Normalize the substituted square root to the inverse of the original radicand. -/
def rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand : CalculusRule := { rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution with
  id := rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution.id ++ "InverseRadicand"
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .mul
    (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.var "x") (.int 4)))) (.pow (.var "a") (.int (-1)))) (.int 2))
    (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 4))))) (.int (-1)))] }

/-- Instance: `a=-1`, `b=c=d=1`, at `x=2`; the printed normalization takes a root on its cut. -/
theorem rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand_holds_complex : rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.substitution_holds_of_symbolicDerivative_without_factor
    (derivative% (ruleForSubstitutionVariable rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand))
    (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand)) rfl rfl (by decide) fun env hc t hF _ => ?_
  simp only [rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionInverseRadicand, rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  let Q := a + b * t ^ 4
  let J := c + d * t ^ 4
  let L := InterpretationLaws.complex
  have ha := hc.2.1
  have hj : J ≠ 0 := hF.2
  have hp : PowerExtension.complex.powDefined Q (1 * 4⁻¹) :=
    InterpretationLaws.of_int_or_of_not_dvd 1 4 (by decide) (by norm_num) hF.1
  have hcut : Q ∈ Complex.slitPlane := hp.resolve_right fun h =>
    InterpretationLaws.not_exists_int_and_of_not_dvd (Q := fun _ => Q ≠ 0) 1 4 (by decide) (by norm_num) ⟨_, h.2.choose_spec, h.1⟩
  have hq := Complex.slitPlane_ne_zero hcut
  let W := PowerExtension.complex.pow Q (1 * 4⁻¹)
  have hw : W ≠ 0 := L.pow_ne hp
  have hw4 : W ^ 4 = Q := by
    change (Q ^ ((1 : ℂ) * 4⁻¹)) ^ (4 : ℕ) = Q
    rw [← Complex.cpow_nat_mul]; norm_num
  have hs : FieldInterpretation.complex.root Q⁻¹ 2 = (W ^ 2)⁻¹ := by
    change Q⁻¹ ^ (2⁻¹ : ℂ) = _
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hcut).1]
    congr 1
    change _ = (Q ^ ((1 : ℂ) * 4⁻¹)) ^ (2 : ℕ)
    rw [← Complex.cpow_nat_mul]; norm_num
  have hR : (1 + -1 * b * (t * W⁻¹) ^ 4) * a⁻¹ = Q⁻¹ := by
    rw [mul_pow, inv_pow, hw4]
    field_simp [ha, hq]
    dsimp [Q]; ring
  have hJ : c + -1 * (b * c + -1 * a * d) * (t * W⁻¹) ^ 4 = a * J * Q⁻¹ := by
    rw [mul_pow, inv_pow, hw4]
    field_simp [hq]
    dsimp [Q, J]; ring
  have hdef : FieldInterpretation.complex.rootDefined Q⁻¹ 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl (inv_mem_slitPlane hcut)⟩
  have he : W⁻¹ + t * (-1 * (W ^ 2)⁻¹ * (1 * 4⁻¹ * (W * Q⁻¹) * (b * (4 * t ^ 3)))) =
      a * W⁻¹ * Q⁻¹ := by
    field_simp [hw, hq]
    dsimp [Q]; ring
  refine ⟨⟨hF.1, hw⟩, ?_⟩
  change (((a ≠ 0 ∧ FieldInterpretation.complex.rootDefined _ 2) ∧ _) ∧ _) ∧ _
  change _ ∧ W * J⁻¹ = _
  rw [L.pow_sub_one hq]
  change _ ∧ W * J⁻¹ = (FieldInterpretation.complex.root _ 2 * _)⁻¹ *
    (W⁻¹ + t * (-1 * (W ^ 2)⁻¹ * (1 * 4⁻¹ * (W * Q⁻¹) * (b * (4 * t ^ 3)))))
  rw [hR, hJ, hs, he]
  refine ⟨⟨⟨⟨ha, hdef⟩, mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hw))
    (mul_ne_zero (mul_ne_zero ha hj) (inv_ne_zero hq))⟩, inv_ne_zero hq⟩, ?_⟩
  field_simp [ha, hw, hj, hq]

end OSR.Rubi
