module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023

@[expose] public section

/-!
# Rubi section 1.1.1.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.2 #17, with the expansion written out -/
def rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_02Rule017TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.1.2 #17, with (a + b x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.2 #21, with the expansion written out -/
def rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_02Rule021TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.1.2 #21, with (a + b x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.2 #12, with the expansion written out -/
def rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "m"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "k")))]) (.args [(.int 0), (.var "m")])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.1.2 #12, with (a + b x)^m multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
