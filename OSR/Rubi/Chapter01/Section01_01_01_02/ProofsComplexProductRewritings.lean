module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsVersion4_16Rules010To023OfTwoLinearPowers -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.heads : List HeadSemantics := []

/-- Instance: `a = c = b = 1`, `d = -1`, at `x = 0`. -/
theorem rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have N := InterpretationLawsNearPoint.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule022OneOverTwoSqrtsOfLinearRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  casesm* _ ∧ _
  have hd : b + d = 0 := by assumption
  have hp : I.lt 0 (a + c) := by assumption
  have e : a * c + -1 * b * (a + -1 * c) * t + -1 * b ^ 2 * t ^ 2 = (a + b * t) * (c + d * t) := by
    linear_combination -t * (a + b * t) * hd
  let k := (a + c) * (2 : ℂ)⁻¹
  have hk : I.lt 0 k := N.lt_mul _ _ hp (N.lt_inv _ (N.lt_nat 2 two_ne_zero))
  have he : (a + b * t) * k + (c + d * t) * k = 2 * k * k := by
    have et : a + b * t + (c + d * t) = 2 * k := by
      dsimp [k]
      linear_combination t * hd
    linear_combination k * et
  have h := N.root_mul_of_positive_weighted_sum (a + b * t) (c + d * t) k k hk hk he
  have hl : I.rootDefined (a + b * t) 2 := by assumption
  have hr : I.rootDefined (c + d * t) 2 := by assumption
  have hv := h.1.2 ⟨hl, hr⟩
  have eq := h.2 hv
  rw [e, eq]
  exact ⟨⟨hv, by assumption⟩, rfl⟩

end OSR.Rubi
