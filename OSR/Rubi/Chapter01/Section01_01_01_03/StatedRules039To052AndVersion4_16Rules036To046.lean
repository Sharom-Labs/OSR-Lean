module

public import OSR.Heads.EllipticE
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.3 #39 -/
def rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "e") (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["e", "f", "b", "c", "d"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200146
  description := "Rubi 4.17.3.0 1.1.1.3 #39"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#39"

/-- The heads `rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule039SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- Rubi 4.17.3.0 1.1.1.3 #44 -/
def rubi01_01_01_03Rule044SqrtLinearOverTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule044SqrtLinearOverTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:44"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["e", "f", "a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200149
  description := "Rubi 4.17.3.0 1.1.1.3 #44"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#44"

/-- The heads `rubi01_01_01_03Rule044SqrtLinearOverTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule044SqrtLinearOverTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- Rubi 4.17.3.0 1.1.1.3 #46 -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200151
  description := "Rubi 4.17.3.0 1.1.1.3 #46"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#46"

/-- The heads `rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 release #46 for `-b/d > 0`. -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200151
  description := "Rubi 4.17.3.0 1.1.1.3 #46"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#46"

/-- The heads `rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- Rubi 4.17.3.0 1.1.1.3 #47 -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:47"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200152
  description := "Rubi 4.17.3.0 1.1.1.3 #47"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#47"

/-- The heads `rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 release #47 for `-b/d > 0`. -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:47"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200152
  description := "Rubi 4.17.3.0 1.1.1.3 #47"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#47"

/-- The heads `rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- Rubi 4.17.3.0 1.1.1.3 #49 -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:49"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200154
  description := "Rubi 4.17.3.0 1.1.1.3 #49"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#49"

/-- The heads `rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 release #49 for `b e - a f ≠ 0`. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:49"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200154
  description := "Rubi 4.17.3.0 1.1.1.3 #49"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#49"

/-- The heads `rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedForm.heads

/-- Rubi 4.17.3.0 1.1.1.3 #51 -/
def rubi01_01_01_03Rule051OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule051OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:51"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200155
  description := "Rubi 4.17.3.0 1.1.1.3 #51"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#51"

/-- The heads `rubi01_01_01_03Rule051OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule051OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- Rubi 4.17.3.0 1.1.1.3 #52 -/
def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:52"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200156
  description := "Rubi 4.17.3.0 1.1.1.3 #52"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#52"

/-- The heads `rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 release #52 for `-b/d > 0`. -/
def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:52"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200156
  description := "Rubi 4.17.3.0 1.1.1.3 #52"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#52"

/-- The heads `rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm.heads

/-- RUBI 1.1.1.3 #36 -/
def rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:36"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "e") (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["e", "f", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200220
  description := "RUBI 1.1.1.3 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:36" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#36"

/-- The heads `rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.1.3 #39 -/
def rubi01_01_01_03Version4_16Rule039SqrtLinearOverTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule039SqrtLinearOverTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["e", "f", "a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200223
  description := "RUBI 1.1.1.3 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#39"

/-- The heads `rubi01_01_01_03Version4_16Rule039SqrtLinearOverTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule039SqrtLinearOverTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.1.3 #41 -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200225
  description := "RUBI 1.1.1.3 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#41"

/-- The heads `rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 #41 for `-b/d > 0`. -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200225
  description := "RUBI 1.1.1.3 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#41"

/-- The heads `rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- RUBI 1.1.1.3 #42 -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200226
  description := "RUBI 1.1.1.3 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#42"

/-- The heads `rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 #42 for `-b/d > 0`. -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1))))])))
  independent := ["b", "c", "d", "e", "f"]
  conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int (-1))))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200226
  description := "RUBI 1.1.1.3 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#42"

/-- The heads `rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.heads

/-- RUBI 1.1.1.3 #44 -/
def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200228
  description := "RUBI 1.1.1.3 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#44"

/-- The heads `rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 #44 for `b e - a f ≠ 0`. -/
def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200228
  description := "RUBI 1.1.1.3 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#44"

/-- The heads `rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedForm.heads

/-- RUBI 1.1.1.3 #45 -/
def rubi01_01_01_03Version4_16Rule045OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule045OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:45"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200229
  description := "RUBI 1.1.1.3 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:45" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#45"

/-- The heads `rubi01_01_01_03Version4_16Rule045OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule045OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 #46 -/
def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200230
  description := "RUBI 1.1.1.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#46"

/-- The heads `rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.1.3 #46 for `-b/d > 0`. -/
def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "f") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 200230
  description := "RUBI 1.1.1.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#46"

/-- The heads `rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm.heads

end

end OSR.Rubi
