module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules002To007OfPowerOfLinearInLogOfTwoLinearPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules014To015OfLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules019To025OfLinearPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsMobiusSubstitutionOrders
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  intro env hc
  apply rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws L env
  intro c h
  simp only [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 0) (by decide))
    simpa [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 1) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 3) (by decide))
    simpa [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 9) (by decide))
    exact h

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  intro env hc
  apply rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws L env
  intro c h
  simp only [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 0) (by decide))
    simpa [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 1) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 3) (by decide))
    simpa [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 10) (by decide))
    exact h

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
