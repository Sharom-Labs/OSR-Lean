module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules010To081
import OSR.FractionalPower.PrincipalValues.OrderConditions
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
import OSR.Rubi.Chapter02.Section02_03.ProofsRules011To081InClosedForm

@[expose] public section

/-!
# Rules of section 2.3 with principal values, whose conditions keep their constants off the cuts

Each theorem follows from the old theorem of the rule (`holdsWithPrincipalValuesWithHeads_of_constants_off_cut`).  The first list has the
constants under roots, the second the conditions that keep them positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate_holds_with_principal_values :
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate.HoldsWithPrincipalValuesWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_constants_off_cut
    [.var "F"]
    [.gt (.int 0) (.var "b"),
      .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))]
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate_holds_complex (by decide) fun _ _ hc => List.forall_mem_cons.2 ⟨.inl (mem_slitPlane_of_mul_log_neg (by simpa [evalWithPowers] using (hc _ (List.mem_cons_self ..)).2.2) (by simpa [evalWithPowers] using (hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2)), List.forall_mem_nil _⟩

end OSR.Rubi
