module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_03_01.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Repeated-root cubic factorizations with the original power intact -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace UnsplitRepeatedCubics
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pw (z : Expr) (n : Int) := Expr.pow z (.int n)
abbrev weight := Expr.pow (add (v "e") (mul (v "f") (v "x"))) (v "m")
abbrev leftSimple := add (mul (.int 3) (v "a")) (mul (mul (.int (-1)) (v "b")) (v "x"))
abbrev rightSimple := add (mul (.int 3) (v "a")) (mul (mul (.int 2) (v "b")) (v "x"))
abbrev scaleSimple := mul (.int 27) (pw (v "a") 2)
abbrev simple := mul (pw scaleSimple (-1)) (mul leftSimple (pw rightSimple 2))
abbrev k := add (pw (v "c") 2) (mul (mul (mul (.int (-1)) (.int 3)) (v "b")) (v "d"))
abbrev leftGeneral := add (add (add (pw (v "c") 3)
  (mul (mul (mul (mul (.int (-1)) (.int 4)) (v "b")) (v "c")) (v "d")))
  (mul (mul (.int 9) (v "a")) (pw (v "d") 2))) (mul (mul (v "d") k) (v "x"))
abbrev rightGeneral := add (add (mul (v "b") (v "c")) (mul (mul (mul (.int (-1)) (.int 9)) (v "a")) (v "d")))
  (mul (mul (.int 2) k) (v "x"))
abbrev scaleGeneral := mul (.int 4) (pw k 3)
abbrev general := mul (pw scaleGeneral (-1)) (mul leftGeneral (pw rightGeneral 2))

private theorem simple_values {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b d x : 𝕜}
    (ha : a ≠ 0) (hq : 4*b^3+27*a^2*d=0) :
    (27*a^2)⁻¹*((3*a+-1*b*x)*(3*a+2*b*x)^2) = a+b*x+d*x^3 := by
  field_simp
  linear_combination -x^3*hq

private theorem general_values {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d x : 𝕜}
    (hK : c^2+-1*3*b*d ≠ 0)
    (hq : b^2*c^2+-1*4*a*c^3+-1*4*b^3*d+18*a*b*c*d+-1*27*a^2*d^2=0) :
    (4*(c^2+-1*3*b*d)^3)⁻¹ *
      ((c^3+-1*4*b*c*d+9*a*d^2+d*(c^2+-1*3*b*d)*x) *
        (b*c+-1*9*a*d+2*(c^2+-1*3*b*d)*x)^2) = a+b*x+c*x^2+d*x^3 := by
  have e1 : (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
      (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 =
        4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 * (a + b * x + c * x ^ 2 + d * x ^ 3) := by
    linear_combination (-27 * a * d ^ 2 - 27 * b * d ^ 2 * x + c ^ 3 + 9 * c ^ 2 * d * x) * hq
  rw [e1, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hK)), one_mul]
end UnsplitRepeatedCubics
open UnsplitRepeatedCubics

/-- Factor the cubic before taking its unchanged power. -/
def rubi01_03_01Rule003UnsplitRepeatedRootFactors : CalculusRule :=
  { rubi01_03_01Rule003CubicPowerRewritingCorrected with
    id := "integration.rubi01_03_01Rule003UnsplitRepeatedRootFactors"
    conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
      .ne (.var "a") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.pow simple (v "p")))] }

private theorem rubi01_03_01Rule003UnsplitRepeatedRootFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule003UnsplitRepeatedRootFactors.conditions rubi01_03_01Rule003UnsplitRepeatedRootFactors.body rubi01_03_01Rule003UnsplitRepeatedRootFactors.result rubi01_03_01Rule003UnsplitRepeatedRootFactors.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule003UnsplitRepeatedRootFactors, rubi01_03_01Rule003CubicPowerRewritingCorrected,
    UnsplitRepeatedCubics.v, UnsplitRepeatedCubics.add, UnsplitRepeatedCubics.mul, UnsplitRepeatedCubics.pw, UnsplitRepeatedCubics.weight, UnsplitRepeatedCubics.simple, UnsplitRepeatedCubics.scaleSimple, UnsplitRepeatedCubics.leftSimple, UnsplitRepeatedCubics.rightSimple] at hc hF ⊢
  read_rule at hc hF ⊢
  have eq := simple_values (x := x) hc.2 hc.1
  rw [eq]
  have hn : 27 * env "a"^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hc.2)
  tauto

theorem rubi01_03_01Rule003UnsplitRepeatedRootFactors_holds_real : rubi01_03_01Rule003UnsplitRepeatedRootFactors.HoldsForAllExponents .real :=
  rubi01_03_01Rule003UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_03_01Rule003UnsplitRepeatedRootFactors_holds_complex : rubi01_03_01Rule003UnsplitRepeatedRootFactors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_03_01Rule003UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.complex
/-- Factor the cubic before taking its unchanged power. -/
def rubi01_03_01Rule012UnsplitRepeatedRootFactors : CalculusRule :=
  { rubi01_03_01Rule012LinearPowerTimesCubicPowerRewriting with
    id := "integration.rubi01_03_01Rule012UnsplitRepeatedRootFactors"
    conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
      .ne (.var "a") (.int 0)]
    result := .var "I1"
    integrals := [("I1", mul weight (.pow simple (v "p")))] }

private theorem rubi01_03_01Rule012UnsplitRepeatedRootFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule012UnsplitRepeatedRootFactors.conditions rubi01_03_01Rule012UnsplitRepeatedRootFactors.body rubi01_03_01Rule012UnsplitRepeatedRootFactors.result rubi01_03_01Rule012UnsplitRepeatedRootFactors.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule012UnsplitRepeatedRootFactors, rubi01_03_01Rule012LinearPowerTimesCubicPowerRewriting,
    UnsplitRepeatedCubics.v, UnsplitRepeatedCubics.add, UnsplitRepeatedCubics.mul, UnsplitRepeatedCubics.pw, UnsplitRepeatedCubics.weight, UnsplitRepeatedCubics.simple, UnsplitRepeatedCubics.scaleSimple, UnsplitRepeatedCubics.leftSimple, UnsplitRepeatedCubics.rightSimple] at hc hF ⊢
  read_rule at hc hF ⊢
  have eq := simple_values (x := x) hc.2 hc.1
  rw [eq]
  have hn : 27 * env "a"^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hc.2)
  tauto

theorem rubi01_03_01Rule012UnsplitRepeatedRootFactors_holds_real : rubi01_03_01Rule012UnsplitRepeatedRootFactors.HoldsForAllExponents .real :=
  rubi01_03_01Rule012UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_03_01Rule012UnsplitRepeatedRootFactors_holds_complex : rubi01_03_01Rule012UnsplitRepeatedRootFactors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_03_01Rule012UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.complex
/-- Factor the cubic before taking its unchanged power. -/
def rubi01_03_01Rule013UnsplitRepeatedRootFactors : CalculusRule :=
  { rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingCorrected with
    id := "integration.rubi01_03_01Rule013UnsplitRepeatedRootFactors"
    conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
      .ne (.var "a") (.int 0)]
    result := .var "I1"
    integrals := [("I1", mul weight (.pow simple (v "p")))] }

private theorem rubi01_03_01Rule013UnsplitRepeatedRootFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule013UnsplitRepeatedRootFactors.conditions rubi01_03_01Rule013UnsplitRepeatedRootFactors.body rubi01_03_01Rule013UnsplitRepeatedRootFactors.result rubi01_03_01Rule013UnsplitRepeatedRootFactors.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule013UnsplitRepeatedRootFactors, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingCorrected,
    UnsplitRepeatedCubics.v, UnsplitRepeatedCubics.add, UnsplitRepeatedCubics.mul, UnsplitRepeatedCubics.pw, UnsplitRepeatedCubics.weight, UnsplitRepeatedCubics.simple, UnsplitRepeatedCubics.scaleSimple, UnsplitRepeatedCubics.leftSimple, UnsplitRepeatedCubics.rightSimple] at hc hF ⊢
  read_rule at hc hF ⊢
  have eq := simple_values (x := x) hc.2 hc.1
  rw [eq]
  have hn : 27 * env "a"^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hc.2)
  tauto

theorem rubi01_03_01Rule013UnsplitRepeatedRootFactors_holds_real : rubi01_03_01Rule013UnsplitRepeatedRootFactors.HoldsForAllExponents .real :=
  rubi01_03_01Rule013UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_03_01Rule013UnsplitRepeatedRootFactors_holds_complex : rubi01_03_01Rule013UnsplitRepeatedRootFactors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_03_01Rule013UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.complex
/-- Factor the cubic before taking its unchanged power. -/
def rubi01_03_01Rule018UnsplitRepeatedRootFactors : CalculusRule :=
  { rubi01_03_01Rule018LinearPowerTimesCubicPowerRewriting with
    id := "integration.rubi01_03_01Rule018UnsplitRepeatedRootFactors"
    conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "c") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0)]
    result := .var "I1"
    integrals := [("I1", mul weight (.pow general (v "p")))] }

private theorem rubi01_03_01Rule018UnsplitRepeatedRootFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule018UnsplitRepeatedRootFactors.conditions rubi01_03_01Rule018UnsplitRepeatedRootFactors.body rubi01_03_01Rule018UnsplitRepeatedRootFactors.result rubi01_03_01Rule018UnsplitRepeatedRootFactors.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule018UnsplitRepeatedRootFactors, rubi01_03_01Rule018LinearPowerTimesCubicPowerRewriting,
    UnsplitRepeatedCubics.v, UnsplitRepeatedCubics.add, UnsplitRepeatedCubics.mul, UnsplitRepeatedCubics.pw, UnsplitRepeatedCubics.weight, UnsplitRepeatedCubics.general, UnsplitRepeatedCubics.k, UnsplitRepeatedCubics.scaleGeneral, UnsplitRepeatedCubics.leftGeneral, UnsplitRepeatedCubics.rightGeneral] at hc hF ⊢
  read_rule at hc hF ⊢
  have eq := general_values (x := x) hc.1 hc.2
  rw [eq]
  have hn : 4 * (env "c"^2 + -1*3*env "b"*env "d")^3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hc.1)
  tauto

theorem rubi01_03_01Rule018UnsplitRepeatedRootFactors_holds_real : rubi01_03_01Rule018UnsplitRepeatedRootFactors.HoldsForAllExponents .real :=
  rubi01_03_01Rule018UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_03_01Rule018UnsplitRepeatedRootFactors_holds_complex : rubi01_03_01Rule018UnsplitRepeatedRootFactors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_03_01Rule018UnsplitRepeatedRootFactors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
