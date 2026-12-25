module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.4 #3 with absolute values: |x| -/
def rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "q")))))]
  independent := ["f", "m", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  priority := 202812
  description := "RUBI 1.2.3.4 #3, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#3"

/-- The heads of `rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #4 with absolute values: |x| -/
def rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "q")))))]
  independent := ["f", "m", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  priority := 202813
  description := "RUBI 1.2.3.4 #4, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#4"

/-- The heads of `rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #94 with absolute values: |x|, |1 + d x^n/e|, and |e| -/
def rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "e")) (.fn "k" (.args [(.var "q")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "q")])) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.var "q"))))]
  independent := ["m", "d", "e", "mn", "q", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)]
  priority := 202913
  description := "RUBI 1.2.3.4 #94, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:94" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#94"

/-- The heads of `rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #95 with absolute values: |x|, |1 + d x^(-mn)/e|, and |e| -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "e")) (.fn "k" (.args [(.var "q")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "mn") (.var "q")) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "k" (.args [(.var "q")])) (.var "mn"))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-2)) (.var "mn"))))) (.var "p"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "mn") (.var "q")))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1)))))) (.var "q"))))]
  independent := ["m", "d", "e", "mn", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "mn")),
    .int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)]
  priority := 202914
  description := "RUBI 1.2.3.4 #95, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:95" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#95"

/-- The heads of `rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #96 with absolute values: |x| and |c + b x^n + a x^(2 n)| -/
def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:96"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "mn")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "mn2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "n"))) (.app2 .mul (.int (-2)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-2)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.var "p"))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "mn", "c", "mn2", "p"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn")),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 202915
  description := "RUBI 1.2.3.4 #96, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:96" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#96"

/-- The heads of `rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #97 with absolute values: |x| and |c + a x^(2 n)| -/
def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:97"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "mn2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-2)) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "n"))) (.app2 .mul (.int (-2)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-2)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.var "p"))))]
  independent := ["m", "d", "e", "n", "q", "a", "c", "mn2", "p"]
  conditions := [.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n")),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 202916
  description := "RUBI 1.2.3.4 #97, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:97" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#97"

/-- The heads of `rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #98 with absolute values: |x| -/
def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:98"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.var "x")) (.var "m"))))]
  independent := ["f", "m", "d", "e", "mn", "q", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
  priority := 202917
  description := "RUBI 1.2.3.4 #98, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:98" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#98"

/-- The heads of `rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #101 with absolute values: |x| and |b + a x^n + c x^(2 n)| -/
def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "mn")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.var "p"))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "mn", "c", "p"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 202920
  description := "RUBI 1.2.3.4 #101, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:101" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#101"

/-- The heads of `rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #12 with absolute values: |b/2 + c x^n| -/
def rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "c") (.int 0)]
  priority := 202925
  description := "RUBI 1.2.3.4 #12, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#12"

/-- The heads of `rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #19 with absolute values: |d + e x^n| and |a/d + c x^n/e| -/
def rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202928
  description := "RUBI 1.2.3.4 #19, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#19"

/-- The heads of `rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #20 with absolute values: |d + e x^n| and |a/d + c x^n/e| -/
def rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202929
  description := "RUBI 1.2.3.4 #20, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#20"

/-- The heads of `rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
