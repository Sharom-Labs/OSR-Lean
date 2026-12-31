module

public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.PolyLog

@[expose] public section

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus

/-- Unweighted affine Tan logarithm; no real: nums1#i has no real meaning. -/
noncomputable def rubiExtension03_05TanLogExponentialBase : CalculusRule where
  id := "integration.rubiExtension03_05TanLogExponentialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x")))))])))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 0
  description := "Unweighted affine Tan logarithm; no real: nums1#i has no real meaning"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanLogExponentialBase.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- Positive affine power times an affine Tan logarithm; no real: nums1#i has no real meaning. -/
noncomputable def rubiExtension03_05TanLogExponentialWeight : CalculusRule where
  id := "integration.rubiExtension03_05TanLogExponentialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x")))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 1
  description := "Positive affine power times an affine Tan logarithm; no real: nums1#i has no real meaning"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanLogExponentialWeight.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Unweighted affine Cot logarithm; no real: nums1#i has no real meaning. -/
noncomputable def rubiExtension03_05CotLogExponentialBase : CalculusRule where
  id := "integration.rubiExtension03_05CotLogExponentialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))])))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 2
  description := "Unweighted affine Cot logarithm; no real: nums1#i has no real meaning"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CotLogExponentialBase.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- Positive affine power times an affine Cot logarithm; no real: nums1#i has no real meaning. -/
noncomputable def rubiExtension03_05CotLogExponentialWeight : CalculusRule where
  id := "integration.rubiExtension03_05CotLogExponentialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.var "x")))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 3
  description := "Positive affine power times an affine Cot logarithm; no real: nums1#i has no real meaning"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CotLogExponentialWeight.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Unweighted affine Tanh logarithm with a reflected exponential slope. -/
noncomputable def rubiExtension03_05TanhLogExponentialReflectedBase : CalculusRule where
  id := "integration.rubiExtension03_05TanhLogExponentialReflectedBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))])))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ge (.int 0) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))), .ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.var "b"))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 4
  description := "Unweighted affine Tanh logarithm with a reflected exponential slope"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanhLogExponentialReflectedBase.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Positive affine power times a reflected-chart Tanh logarithm. -/
noncomputable def rubiExtension03_05TanhLogExponentialReflectedWeight : CalculusRule where
  id := "integration.rubiExtension03_05TanhLogExponentialReflectedWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ge (.int 0) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.var "b"))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 5
  description := "Positive affine power times a reflected-chart Tanh logarithm"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanhLogExponentialReflectedWeight.heads : List OSR.HeadSemantics := []

/-- Unweighted affine Tanh logarithm. -/
noncomputable def rubiExtension03_05TanhLogExponentialBase : CalculusRule where
  id := "integration.rubiExtension03_05TanhLogExponentialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))])))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 6
  description := "Unweighted affine Tanh logarithm"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanhLogExponentialBase.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Positive affine power times an affine Tanh logarithm. -/
noncomputable def rubiExtension03_05TanhLogExponentialWeight : CalculusRule where
  id := "integration.rubiExtension03_05TanhLogExponentialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.var "b"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 7
  description := "Positive affine power times an affine Tanh logarithm"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanhLogExponentialWeight.heads : List OSR.HeadSemantics := []

/-- Coth with a monomial exponential numerator. -/
noncomputable def rubiExtension03_05CothLogMonomialNumerator : CalculusRule where
  id := "integration.rubiExtension03_05CothLogMonomialNumerator"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))])) (.app2 .mul (.app1 .ln (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0), .ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.var "b"))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 8
  description := "Coth with a monomial exponential numerator"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogMonomialNumerator.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Coth with a nonpositive numerator letter and a positive exponential denominator letter. -/
noncomputable def rubiExtension03_05CothLogComplementDenominator : CalculusRule where
  id := "integration.rubiExtension03_05CothLogComplementDenominator"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))))]))) (.app2 .mul (.app1 .ln (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .ge (.int 0) (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 9
  description := "Coth with a nonpositive numerator letter and a positive exponential denominator letter"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogComplementDenominator.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Coth with two positive exponential letters. -/
noncomputable def rubiExtension03_05CothLogComplementBoth : CalculusRule where
  id := "integration.rubiExtension03_05CothLogComplementBoth"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))])) (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))))) (.int 2))) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))))])))) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .ln (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.app2 .mul (.app1 .ln (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))) (.int 2))) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .gt (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 10
  description := "Coth with two positive exponential letters"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogComplementBoth.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Unweighted affine Coth logarithm. -/
noncomputable def rubiExtension03_05CothLogExponentialBase : CalculusRule where
  id := "integration.rubiExtension03_05CothLogExponentialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))])))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 11
  description := "Unweighted affine Coth logarithm"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogExponentialBase.heads : List OSR.HeadSemantics := [OSR.Heads.polyLog]

/-- Positive affine power times an affine Coth logarithm. -/
noncomputable def rubiExtension03_05CothLogExponentialWeight : CalculusRule where
  id := "integration.rubiExtension03_05CothLogExponentialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 12
  description := "Positive affine power times an affine Coth logarithm"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CothLogExponentialWeight.heads : List OSR.HeadSemantics := []

/-- Tan logarithm with a monomial exponential numerator; no real: the monomial selector forces a=b=0, so the log argument is zero. -/
noncomputable def rubiExtension03_05TanLogMonomialBase : CalculusRule where
  id := "integration.rubiExtension03_05TanLogMonomialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))) (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))])) (.pow (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1)))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0), .ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 13
  description := "Tan logarithm with a monomial exponential numerator; no real: the monomial selector forces a=b=0, so the log argument is zero"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanLogMonomialBase.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- Tan logarithm with a monomial exponential numerator and positive affine weight; no real: the monomial selector forces a=b=0, so the log argument is zero. -/
noncomputable def rubiExtension03_05TanLogMonomialWeight : CalculusRule where
  id := "integration.rubiExtension03_05TanLogMonomialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .eq (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))) (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args [])))))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 14
  description := "Tan logarithm with a monomial exponential numerator and positive affine weight; no real: the monomial selector forces a=b=0, so the log argument is zero"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05TanLogMonomialWeight.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Cot logarithm with a monomial exponential numerator; no real: the monomial selector forces a=b=0, so the log argument is zero. -/
noncomputable def rubiExtension03_05CotLogMonomialBase : CalculusRule where
  id := "integration.rubiExtension03_05CotLogMonomialBase"
  shape := .antideriv
  x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))) (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))])) (.pow (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1)))))
  integrals := []
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 15
  description := "Cot logarithm with a monomial exponential numerator; no real: the monomial selector forces a=b=0, so the log argument is zero"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CotLogMonomialBase.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.polyLog]

/-- Cot logarithm with a monomial exponential numerator and positive affine weight; no real: the monomial selector forces a=b=0, so the log argument is zero. -/
noncomputable def rubiExtension03_05CotLogMonomialWeight : CalculusRule where
  id := "integration.rubiExtension03_05CotLogMonomialWeight"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x"))))))))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.int (-1)) (.var "d"))) (.var "x")))))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .eq (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.head ⟨"nums1", "i"⟩ (.args []))))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  priority := 16
  description := "Cot logarithm with a monomial exponential numerator and positive affine weight; no real: the monomial selector forces a=b=0, so the log argument is zero"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_05CotLogMonomialWeight.heads : List OSR.HeadSemantics := [OSR.Heads.imaginaryUnit]

end OSR.RubiExtension.Logarithms
