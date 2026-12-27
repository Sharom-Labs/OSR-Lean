module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

/-! # Shift two affine magnitudes without splitting their phases -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

/-- Shift both affine magnitudes by half, keeping the phase of each base. -/
def rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts : CalculusRule :=
  let U := add (v "d1") (mul (v "e1") (v "x"))
  let V := add (v "d2") (mul (v "e2") (v "x"))
  let F := .pow (add (v "f") (mul (v "g") (v "x"))) (v "m")
  let A := .pow (add (v "a") (mul (v "b") (.app1 .arccosh (mul (v "c") (v "x"))))) (v "n")
  { rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts"
    conditions := []
    integrals := [("I1", shiftedWithWeight U (v "p") (shiftedWithWeight V (v "p") (mul F A)))]
    description := "Shift each affine magnitude by half and retain both phases" }

private theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts, rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting, shiftedWithWeight] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨⟨hF, hU⟩, hV⟩, hA⟩ := hF
  obtain ⟨ha, ha0, hr, hw, hp, he⟩ := S _ _ hU
  obtain ⟨ja, ja0, jr, jw, jp, je⟩ := S _ _ hV
  have hs := L.root_ne_zero hr ha0
  have js := L.root_ne_zero jr ja0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩,
    ⟨⟨⟨⟨ja, jr⟩, js⟩, ⟨hF, hA⟩, ⟨⟨ja, ja0⟩, jw⟩, ja, jp⟩,
      ⟨⟨ha, ha0⟩, hw⟩, ha, hp⟩⟩, ?_⟩
  rw [combine_weight js je, combine_weight hs he]
  ring

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts_holds_real :
    rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts.HoldsForAllExponents .real :=
  rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts_holds_of_laws .real half_shift_real

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts_holds_complex :
    rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewritingWithMagnitudeHalfShifts_holds_of_laws .complex half_shift_complex

end OSR.Rubi
