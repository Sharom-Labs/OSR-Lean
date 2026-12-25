module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012

@[expose] public section

/-!
# Rubi section 1.2.1.1: integrals with the partial fractions written out

RUBI's results for these rules only name `ExpandIntegrand`.  Here the integral has the partial
fractions themselves, as two sums, for negative integer exponents.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.1 #13, with the partial fractions written out -/
def rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions : CalculusRule := {rubi01_02_01_01Rule013QuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.var "k"))) (.pow (.int 1) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.var "x") (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.int 1) (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))])))]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  description := "RUBI 1.2.1.1 #13, with the partial fractions of (b x + c x^2)^p for a negative integer p"}

/-- The heads `rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
