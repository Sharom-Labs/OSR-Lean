module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules019To042

@[expose] public section

/-!
# Rubi section 4.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.5 #19, with the expansion written out -/
def rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected : CalculusRule := {rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluated with
  id := "integration.rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.5 #19, with (a cos[c + d x] + b sin[c + d x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule019SinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.5 #20, with the expansion written out -/
def rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected : CalculusRule := {rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluated with
  id := "integration.rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.var "k")])) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "n")])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 4.1.5 #20, with (a cos[c + d x] + b sin[c + d x])^n multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule020CosPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 4.1.5 #39, with the expansion written out -/
def rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected : CalculusRule := {rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluated with
  id := "integration.rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.5 #39, with (a cos[c + d x] + b sin[c + d x])^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule039CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
