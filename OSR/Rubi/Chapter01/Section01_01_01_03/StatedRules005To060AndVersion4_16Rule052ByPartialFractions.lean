module

public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules005To017AndVersion4_16Rules005To016
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.1.3: integrals with the partial fractions written out

RUBI's results for these rules only name `ExpandIntegrand`.  Here the integral has the partial
fractions themselves, as two sums, for negative integer exponents.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.3 #5, with the partial fractions written out -/
def rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions : CalculusRule := {rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "p"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "f")) (.var "k"))) (.pow (.var "d") (.app2 .mul (.int (-1)) (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "k") (.var "n"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1))), (.var "k")])) (.pow (.var "d") (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "f")) (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "k") (.var "p"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))]))))]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  description := "RUBI 1.1.1.3 #5, with the partial fractions of (c + d x)^n (e + f x)^p for negative integers n and p"}

/-- The heads `rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #60, with the partial fractions written out -/
def rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions : CalculusRule := {rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "k"))) (.pow (.var "b") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "k") (.var "m"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "m"))) (.int (-1))), (.var "k")])) (.pow (.var "b") (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "k") (.var "n"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.int (-1)))]))))]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "RUBI 1.1.1.3 #60, with the partial fractions of (a + b x)^m (c + d x)^n for negative integers m and n"}

/-- The heads `rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.3 #52, with the partial fractions written out -/
def rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions : CalculusRule := {rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1))), (.var "k")])) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "k"))) (.pow (.var "b") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "k") (.var "m"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.int (-1)))])) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "m"))) (.int (-1))), (.var "k")])) (.pow (.var "b") (.var "k"))) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "k") (.var "n"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.int (-1)))]))))]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "RUBI 1.1.1.3 #52, with the partial fractions of (a + b x)^m (c + d x)^n for negative integers m and n"}

/-- The heads `rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
