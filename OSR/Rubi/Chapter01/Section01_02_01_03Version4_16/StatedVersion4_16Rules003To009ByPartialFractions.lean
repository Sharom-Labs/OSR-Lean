module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To082

@[expose] public section

/-!
# Rubi section 1.2.1.3: integrals with the partial fractions written out

RUBI's results for these rules only name `ExpandIntegrand`.  Here the integral has the partial
fractions themselves, as two sums, for negative integer exponents.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.3 #3, with the partial fractions written out -/
def rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions : CalculusRule := {rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.var "k"))) (.pow (.int 1) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.var "x") (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.int 1) (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))]))))]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  description := "RUBI 1.2.1.3 #3, with the partial fractions of (b x + c x^2)^p for a negative integer p"}

/-- The heads `rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule003XPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #9, with the partial fractions written out -/
def rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions : CalculusRule := {rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.var "k"))) (.pow (.int 1) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.var "x") (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.int 1) (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))]))))]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  description := "RUBI 1.2.1.3 #9, with the partial fractions of (b x + c x^2)^p for a negative integer p"}

/-- The heads `rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule009LinearPowerTimesLinearTimesQuadraticPowerUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
