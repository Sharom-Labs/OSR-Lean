module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum

@[expose] public section

/-! # Two affine angles: Rubi-facing statements

Generated from `rubi-extension/*.m` by `scripts/check_rubi_extension.py --write`. -/

namespace OSR.RubiExtension

open OSR OSR.Calculus

def rubiExtension04_07AlignedSines : CalculusRule where
  id := "integration.rubiExtension04_07AlignedSines"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.var "d") (.var "b"),
    .int (.var "m"),
    .int (.var "n"),
    .eq (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.int 0)]
  priority := 90000
  description := "AlignedSines"
  provenance := ⟨.authored, [⟨"OSR Rubi extension", "rubi-extension/4.7.m", none, none⟩]⟩

noncomputable def rubiExtension04_07AlignedSines.heads : List HeadSemantics := []

def rubiExtension04_07SplitSines : CalculusRule where
  id := "integration.rubiExtension04_07SplitSines"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "i" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"combinat1", "binomial"⟩ (.args [(.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))), (.var "i")]))) (.pow (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.int (-1)))) (.var "i"))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .mul (.int (-1)) (.var "i"))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "i") (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.var "m")))))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .mul (.int (-1)) (.var "i"))) (.app2 .mul (.int (-1)) (.app2 .mul (.int (-1)) (.var "n"))))))]) (.args [(.int 0), (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))])))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.var "d") (.var "b"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.int 0)]
  priority := 90001
  description := "SplitSines"
  provenance := ⟨.authored, [⟨"OSR Rubi extension", "rubi-extension/4.7.m", none, none⟩]⟩

noncomputable def rubiExtension04_07SplitSines.heads : List HeadSemantics := [OSR.Heads.finiteSum, OSR.Heads.binomial]

end OSR.RubiExtension
