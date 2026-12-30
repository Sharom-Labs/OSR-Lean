module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Split the unweighted pole of order three halves -/
namespace OSR.RubiExtension.SplitThreeBinomialSecondKind

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev inv (z : Expr) := pwr z (i (-1))
abbrev xx := pwr x (i 2)
abbrev U := add (v "a") (mul (v "b") xx)
abbrev V := add (v "c") (mul (v "d") xx)
abbrev W := add (v "e") (mul (v "f") xx)
abbrev half := inv (i 2)
abbrev minusHalf := mul (i (-1)) half
abbrev minusThreeHalves := mul (i (-3)) half
abbrev product (q r : Expr) := mul (mul (pwr U minusHalf) (pwr V q)) (pwr W r)
abbrev body := product minusHalf minusThreeHalves
abbrev secondResidual := product half minusThreeHalves
abbrev firstResidual := product minusHalf minusHalf
abbrev det := sub (mul (v "c") (v "f")) (mul (v "d") (v "e"))
abbrev result := mul (inv det) (sub (mul (v "f") (v "I1")) (mul (v "d") (v "I2")))
abbrev conditions : List Condition := [.ne det (i 0)]

def rubiExtension01_01_02SplitThreeBinomialSecondKind : CalculusRule where
  id := "integration.rubiExtension01_01_02SplitThreeBinomialSecondKind"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", secondResidual), ("I2", firstResidual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900004
  description := "Split the unweighted pole of order three halves into first and second kind"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", secondResidual), ("I2", firstResidual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let u := a+b*t^2; let v₁ := c+d*t^2; let w := e+f*t^2
  let k := c*f-d*e
  let j : K := -2⁻¹
  let l : K := -3*2⁻¹
  have hk : k ≠ 0 := by simpa [exprValue,k,c,d,e,f] using hc.1.2.2
  have hn (j : ℤ) (hOdd : j % 2 = 1) (n : ℤ) : (j:K)*2⁻¹ ≠ n := by
    intro h
    have he : (j:K) = 2*(n:K) := by field_simp at h; linear_combination h
    have h' : j = 2*n := by exact_mod_cast he
    omega
  have hj : ∀ n : ℤ, j ≠ n := by simpa [j] using hn (-1) (by decide)
  have hl : ∀ n : ℤ, l ≠ n := by simpa [l] using hn (-3) (by decide)
  have hargs : (P.powDefined u j ∧ P.powDefined v₁ j) ∧ P.powDefined w l := by
    have hraw : (((∃ n : ℤ, j = n ∧ (n < 0 → u ≠ 0)) ∨ P.powDefined u j) ∧
        ((∃ n : ℤ, j = n ∧ (n < 0 → v₁ ≠ 0)) ∨ P.powDefined v₁ j)) ∧
        ((∃ n : ℤ, l = n ∧ (n < 0 → w ≠ 0)) ∨ P.powDefined w l) := by
      simpa [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,L.pow.pow_neg_one,u,v₁,w,a,b,c,d,e,f,j,l] using hF
    simpa only [hj,hl,false_and,exists_false,false_or] using hraw
  obtain ⟨⟨hu,hv⟩,hw⟩ := hargs
  have hhalf : j+1 = 2⁻¹ := by dsimp [j]; ring
  have hshift : l+1 = j := by dsimp [j,l]; ring
  have hV := L.pow.defined_add_one hv
  have hW := L.pow.defined_add_one hw
  rw [hhalf] at hV
  rw [hshift] at hW
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,L.pow.pow_neg_one]
    exact ⟨⟨⟨Or.inr hu,Or.inr hV⟩,Or.inr (by simpa [l] using hw)⟩,⟨Or.inr hu,Or.inr hv⟩,Or.inr hW⟩
  · simp [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,k,c,d,e,f,hk]
  · suffices k⁻¹*(f*(P.pow u j * P.pow v₁ 2⁻¹ * P.pow w l) - d*(P.pow u j * P.pow v₁ j * P.pow w j)) =
        P.pow u j * P.pow v₁ j * P.pow w l by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,u,v₁,w,a,b,c,d,e,f,j,l,k] using this
    rw [← hhalf, L.pow.pow_add_one _ (L.pow.ne_zero _ _ hv)]
    have he : P.pow w j = P.pow w l * w := by
      rw [← hshift, L.pow.pow_add_one _ (L.pow.ne_zero _ _ hw)]
    rw [he]

    field_simp [hk]
    dsimp [k,v₁,w]
    ring

theorem rubiExtension01_01_02SplitThreeBinomialSecondKind_holds_real :
    rubiExtension01_01_02SplitThreeBinomialSecondKind.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02SplitThreeBinomialSecondKind_holds_complex :
    rubiExtension01_01_02SplitThreeBinomialSecondKind.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.SplitThreeBinomialSecondKind
