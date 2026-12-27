module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.MagnitudeHalfShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.MagnitudePowerTransfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Shift half a power on the magnitude of the quadratic under inverse-sine weights -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudeHalfShift

namespace InverseSineHalfShift05

abbrev q := add (v "d") (mul (v "e") (.pow (v "x") (i 2)))
abbrev firstWeight := Expr.pow (add (v "f") (mul (v "g") (v "x"))) (v "m")
abbrev inverseSineWeight (cosine : Bool) := Expr.pow
  (add (v "a") (mul (v "b") (.app1 (if cosine then .arccos else .arcsin) (mul (v "c") (v "x"))))) (v "n")
abbrev weight (cosine : Bool) := mul firstWeight (inverseSineWeight cosine)
abbrev raised (cosine : Bool) := shiftedWithWeight q (v "p") (weight cosine)

abbrev lowered (cosine : Bool) :=
  let r := Expr.app1 .abs q
  mul (sqrt r) (mul (weight cosine) (mul (.pow (mul q (inv r)) (v "p"))
    (.pow r (add (v "p") (mul (i (-1)) (inv (i 2)))))))

private theorem lower_half {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : MagnitudePowerTransfer.Laws I P) {u p : 𝕜} (h : P.powDefined u p) :
    let r := I.fn .abs u
    I.fnDefined .abs u ∧ r ≠ 0 ∧ I.rootDefined r 2 ∧
      P.powDefined (u * r⁻¹) p ∧ P.powDefined r (p + -2⁻¹) ∧
        I.root r 2 * (P.pow (u * r⁻¹) p * P.pow r (p + -2⁻¹)) = P.pow u p := by
  dsimp only
  have hr := S.pos (L.pow.ne_zero _ _ h)
  have r0 := L.pow.ne_zero _ _ (S.powPos (p := p) hr)
  obtain ⟨hd, he⟩ := S.split h
  refine ⟨S.absDefined _, r0, L.root_of_half _ 2⁻¹ 1 (S.powPos hr) (by norm_num), hd, S.powPos hr, ?_⟩
  rw [← L.pow_half _ r0, mul_left_comm, ← S.addPow hr, show 2⁻¹ + (p + -2⁻¹) = p by ring, he]

end InverseSineHalfShift05

open InverseSineHalfShift05

/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_05Rule029HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_05Rule029HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:17"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body
  result := .var "I1"
  integrals := [("I1", lowered false)]
  independent := rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.independent
  conditions := []
  priority := rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.priority
  description := "RUBI 5.1.5 #17: shift a half power on the positive magnitude"
  provenance := rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.provenance

private theorem rubi05_01_05Rule029HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : MagnitudePowerTransfer.Laws I P) :
    let r := rubi05_01_05Rule029HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_05Rule029HalfShiftWithMagnitude, rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, lowered, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := lower_half L S hQ
  simp only [neg_one_mul]
  refine ⟨⟨⟨ha, hr⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" + env "g" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * x)) (env "n") = T
  linear_combination (W * T) * he

theorem rubi05_01_05Rule029HalfShiftWithMagnitude_holds_real : rubi05_01_05Rule029HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_05Rule029HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_05Rule029HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule029HalfShiftWithMagnitude, rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_05Rule029HalfShiftWithMagnitude_holds_complex : rubi05_01_05Rule029HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule029HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_05Rule029HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule029HalfShiftWithMagnitude, rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩


/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_05Rule030HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_05Rule030HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:18"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body
  result := .var "I1"
  integrals := [("I1", lowered true)]
  independent := rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.independent
  conditions := []
  priority := rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.priority
  description := "RUBI 5.1.5 #18: shift a half power on the positive magnitude"
  provenance := rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.provenance

private theorem rubi05_01_05Rule030HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : MagnitudePowerTransfer.Laws I P) :
    let r := rubi05_01_05Rule030HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_05Rule030HalfShiftWithMagnitude, rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, lowered, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := lower_half L S hQ
  simp only [neg_one_mul]
  refine ⟨⟨⟨ha, hr⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" + env "g" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * x)) (env "n") = T
  linear_combination (W * T) * he

theorem rubi05_01_05Rule030HalfShiftWithMagnitude_holds_real : rubi05_01_05Rule030HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_05Rule030HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_05Rule030HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule030HalfShiftWithMagnitude, rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_05Rule030HalfShiftWithMagnitude_holds_complex : rubi05_01_05Rule030HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule030HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_05Rule030HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule030HalfShiftWithMagnitude, rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩


/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_05Rule037HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_05Rule037HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:25"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body
  result := .var "I1"
  integrals := [("I1", raised false)]
  independent := rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.independent
  conditions := []
  priority := rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.priority
  description := "RUBI 5.1.5 #25: shift a half power on the positive magnitude"
  provenance := rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.provenance

private theorem rubi05_01_05Rule037HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi05_01_05Rule037HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_05Rule037HalfShiftWithMagnitude, rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, raised, shiftedWithWeight, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" + env "g" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * x)) (env "n") = T
  rw [combine_weight hs he]
  ring

theorem rubi05_01_05Rule037HalfShiftWithMagnitude_holds_real : rubi05_01_05Rule037HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_05Rule037HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_05Rule037HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule037HalfShiftWithMagnitude, rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_05Rule037HalfShiftWithMagnitude_holds_complex : rubi05_01_05Rule037HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule037HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_05Rule037HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule037HalfShiftWithMagnitude, rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩


/-- Move a square root on the magnitude and leave the quadratic phase unchanged. -/
def rubi05_01_05Rule038HalfShiftWithMagnitude : CalculusRule where
  id := "integration.rubi05_01_05Rule038HalfShiftWithMagnitude"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:26"
  shape := .antiderivRec; x := "x"
  body := rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body
  result := .var "I1"
  integrals := [("I1", raised true)]
  independent := rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.independent
  conditions := []
  priority := rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.priority
  description := "RUBI 5.1.5 #26: shift a half power on the positive magnitude"
  provenance := rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.provenance

private theorem rubi05_01_05Rule038HalfShiftWithMagnitude_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : HalfShiftLaw I P) :
    let r := rubi05_01_05Rule038HalfShiftWithMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi05_01_05Rule038HalfShiftWithMagnitude, rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, raised, shiftedWithWeight, q, weight, firstWeight, inverseSineWeight, ite_true, ite_false, Bool.false_eq_true] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hW, hQ⟩, hT⟩ := hF
  obtain ⟨ha, ha0, hr, hp, hn, he⟩ := S _ _ hQ
  have hs := L.root_ne_zero hr ha0
  refine ⟨⟨⟨⟨ha, hr⟩, hs⟩, ⟨hW, hT⟩, ⟨⟨ha, ha0⟩, hp⟩, ha, hn⟩, ?_⟩
  generalize P.pow (env "f" + env "g" * x) (env "m") = W
  generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * x)) (env "n") = T
  rw [combine_weight hs he]
  ring

theorem rubi05_01_05Rule038HalfShiftWithMagnitude_holds_real : rubi05_01_05Rule038HalfShiftWithMagnitude.HoldsForAllExponents .real :=
  rubi05_01_05Rule038HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.real half_shift_real

example :
    let env : String → ℝ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .real .real env rubi05_01_05Rule038HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule038HalfShiftWithMagnitude, rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi05_01_05Rule038HalfShiftWithMagnitude_holds_complex : rubi05_01_05Rule038HalfShiftWithMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule038HalfShiftWithMagnitude_holds_of_laws InterpretationLaws.complex half_shift_complex

example :
    let env : String → ℂ := fun k => if k = "d" then -4 else if k = "f" ∨ k = "x" ∨ k = "a" ∨ k = "p" then 1 else 0
    TermIsDefined .complex .complex env rubi05_01_05Rule038HalfShiftWithMagnitude.body := by
  norm_num [rubi05_01_05Rule038HalfShiftWithMagnitude, rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
