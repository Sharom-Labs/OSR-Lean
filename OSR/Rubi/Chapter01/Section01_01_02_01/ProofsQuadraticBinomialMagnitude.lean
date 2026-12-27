module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRule032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Normalize the quadratic by a positive magnitude -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def quadraticCoefficientMagnitude : Expr := .app2 .add (.app1 .abs (.var "a")) (.app1 .abs (.var "b"))

def rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude : CalculusRule :=
  { rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:33"
    result := .app2 .mul (.pow quadraticCoefficientMagnitude (.var "p")) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.pow quadraticCoefficientMagnitude (.int (-1)))) (.var "p"))]
    offCutComplex := []
    conditions := [] }

private theorem magnitude_scale {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P)
    (hpos : ∀ a b : 𝕜, a ≠ 0 ∨ b ≠ 0 → I.lt 0 (I.fn .abs a + I.fn .abs b) ∧
      I.fn .abs a + I.fn .abs b ≠ 0)
    (hdef : ∀ z, I.fnDefined .abs z) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.conditions rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.body rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.result rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude, rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting, quadraticCoefficientMagnitude] at hF ⊢
  read_rule at hF ⊢
  simp only [assignmentWithIntegrals, List.lookup, List.map, String.reduceEq, Function.update_of_ne,
    not_false_eq_true, ite_false, List.not_mem_nil, List.mem_cons, or_false]
  generalize ha : env "a" = a, hb : env "b" = b, hp : env "p" = p at *
  have hQ := L.pow.ne_zero _ _ hF
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hQ (by simp [h.1, h.2])
  obtain ⟨hM, hm⟩ := hpos a b hab
  let M := I.fn .abs a + I.fn .abs b
  have he : M * ((a + b * x ^ 2) * M⁻¹) = a + b * x ^ 2 := by field_simp [show M ≠ 0 from hm]
  obtain ⟨hC, hB, hV⟩ := L.scale M _ p (.inr hM) (he.symm ▸ hF)
  refine ⟨⟨⟨⟨hdef a, hdef b⟩, hm⟩, hB⟩, ⟨⟨hdef a, hdef b⟩, hC⟩, ?_⟩
  read_rule
  rw [ha, hb, hp]
  exact hV.symm.trans (congrArg (fun q => P.pow q p) he)

theorem rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude_holds_real : rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.HoldsForAllExponents .real := by
  refine magnitude_scale InterpretationLawsNearPoint.real ?_ (fun _ => trivial)
  intro a b h
  change 0 < |a| + |b| ∧ |a| + |b| ≠ 0
  have hp : 0 < |a| + |b| := h.elim
    (fun ha => add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg _))
    (fun hb => add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hb))
  exact ⟨hp, hp.ne'⟩

theorem rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude_holds_complex : rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine magnitude_scale InterpretationLawsNearPoint.complex ?_ (fun _ => trivial)
  intro a b h
  have hp : 0 < ‖a‖ + ‖b‖ := h.elim
    (fun ha => add_pos_of_pos_of_nonneg (norm_pos_iff.mpr ha) (norm_nonneg _))
    (fun hb => add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hb))
  change (0 = 0 ∧ ((‖a‖ : ℂ) + (‖b‖ : ℂ)).im = 0 ∧
    (0 : ℂ).re < ((‖a‖ : ℂ) + (‖b‖ : ℂ)).re) ∧ ((‖a‖ : ℂ) + (‖b‖ : ℂ)) ≠ 0
  refine ⟨⟨rfl, by simp, by simpa using hp⟩, ?_⟩
  exact fun hh => hp.ne' (by simpa using congrArg Complex.re hh)

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1 / 2
    AllConditionsHold .real .real env rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.body := by
  norm_num [rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude, rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting, AllConditionsHold, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else 1 / 2
    AllConditionsHold .complex .complex env rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude.body := by
  norm_num [rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingByCoefficientMagnitude, rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting, AllConditionsHold, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
