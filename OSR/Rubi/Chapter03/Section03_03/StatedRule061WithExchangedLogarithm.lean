module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061

@[expose] public section

/-!
# Rubi section 3.3: another term in the logarithm of the new integral

RUBI's result has `c d^n (e + f x)^(m n)` in place of `c (d (e + f x)^m)^n` in the logarithm of the new integral.  Here the
integral has this term, over ℝ as it is, and over ℂ with a constant `K` in place of `c`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.3 #61, with the exchanged term in the logarithm of the new integral -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected : CalculusRule := {rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting with
  id := "integration.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.app2 .mul (.var "K") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "K"]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n"))), (.app2 .mul (.app2 .mul (.var "K") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n"))))]) (.args [])]
  offCutComplex := []
  description := "RUBI 3.3 #61, for a constant K with c (d (e + f x)^m)^n = K d^n (e + f x)^(m n)"}

/-- The heads `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #61 over ℝ, with the exchanged term in the logarithm of the new integral -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals : CalculusRule := {rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting with
  id := "integration.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n"))))))) (.var "p")))]
  conditions := [.defined (.pow (.var "d") (.var "n")),
    .or (.int (.var "n")) (.or (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .mul (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))))]
  offCutComplex := []
  description := "RUBI 3.3 #61 over ℝ, with c d^n (e + f x)^(m n) in the logarithm"}

/-- The heads `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals.heads : List HeadSemantics := []

end OSR.Rubi
