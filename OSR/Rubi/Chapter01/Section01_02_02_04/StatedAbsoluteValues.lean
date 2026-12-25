module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.4: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.4 #8 with absolute values: |b/2 + c x²| -/
def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "c") (.int 0)]
  priority := 202519
  description := "RUBI 1.2.2.4 #8, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#8"

/-- The heads of `rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.4 #13 with absolute values: |d + e x²| and |a/d + c x²/e| -/
def rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202522
  description := "RUBI 1.2.2.4 #13, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#13"

/-- The heads of `rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.4 #14 with absolute values: |d + e x²| and |a/d + c x²/e| -/
def rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202523
  description := "RUBI 1.2.2.4 #14, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#14"

/-- The heads of `rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.4 #3 with absolute values: |f x|, |e|, and |f| -/
def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "e")) (.fn "k" (.args [(.var "q")]))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "f")) (.app2 .mul (.int 2) (.fn "k" (.args [(.var "q")])))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 2) (.var "q")))))]
  independent := ["f", "m", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202413
  description := "RUBI 1.2.2.4 #3, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#3"

/-- The heads of `rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.4 #4 with absolute values: |f x|, |e|, and |f| -/
def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "e")) (.fn "k" (.args [(.var "q")]))) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "f")) (.app2 .mul (.int 2) (.fn "k" (.args [(.var "q")])))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 2) (.var "q")))))]
  independent := ["f", "m", "e", "q", "a", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 202414
  description := "RUBI 1.2.2.4 #4, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#4"

/-- The heads of `rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
