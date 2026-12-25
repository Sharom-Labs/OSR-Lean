module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRule016

@[expose] public section

/-!
# Rubi section 3.2.2: another term in the logarithm of the new integral

RUBI's result has `e (u/v)^n` in place of `e u^n v^mn` in the logarithm of the new integral.  Here the
integral has this term, over ℝ as it is, and over ℂ with a constant `K` in place of `e`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.2 #16, with the exchanged term in the logarithm of the new integral -/
def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected : CalculusRule := {rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
  id := "integration.rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected"
  integrals := [("I1", .app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "K") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))]
  independent := ["A", "B", "e", "u0", "u1", "n", "v0", "v1", "mn", "p", "K"]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "mn"))), (.app2 .mul (.var "K") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))]) (.args [])]
  offCutComplex := []
  description := "RUBI 3.2.2 #16, for a constant K with e u^n v^mn = K (u/v)^n"}

/-- The heads `rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.2.2 #16 over ℝ, with the exchanged term in the logarithm of the new integral -/
def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals : CalculusRule := {rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting with
  id := "integration.rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals"
  integrals := [("I1", .app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)]
  offCutComplex := []
  description := "RUBI 3.2.2 #16 over ℝ, with e (u/v)^n in the logarithm"}

/-- The heads `rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals` uses, with their registered meanings. -/
noncomputable def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals.heads : List HeadSemantics := []

end OSR.Rubi
