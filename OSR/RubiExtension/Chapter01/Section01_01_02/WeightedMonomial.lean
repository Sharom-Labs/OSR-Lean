module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Monomial terminal with an intact symbolic scale -/
namespace OSR.RubiExtension.WeightedMonomial

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pwr := Expr.pow
abbrev gx := mul (v "g") x
abbrev body := mul (pwr gx (v "m")) (pwr x (v "n"))
abbrev exponentSum := add (add (v "m") (v "n")) (i 1)
abbrev result := mul (mul x body) (pwr exponentSum (i (-1)))
abbrev conditions : List Condition := [.ne exponentSum (i 0)]

def rubiExtension01_01_02WeightedMonomial : CalculusRule where
  id := "integration.rubiExtension01_01_02WeightedMonomial"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["g", "m", "n"]
  priority := 900031
  description := "Integrate a weighted monomial without splitting a principal power"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" conditions body result := by
  intro env hc t ht
  let g := env "g"; let m := env "m"; let n := env "n"
  let k := m+n+1
  have hk : k ≠ 0 := by
    simpa [exprValue,k,g,m,n] using (L.allConditionsHold_of_conditions hc).1.2.2
  refine ⟨ht.mono (fun z hz => ?_), ?_⟩
  · apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    simpa [result,TermIsDefined,exprValue,Expr.closed,Function.update,k,g,m,n,hk] using hz
  · have hs := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    have hm₀ : P.powDefined (g*t) m := by
      simpa [TermIsDefined,exprValue,Expr.closed,Function.update,g,m] using hs.1.2.2
    have hn₀ : P.powDefined t n := by
      simpa [TermIsDefined,exprValue,Expr.closed,Function.update,n] using hs.2.2.2
    have hg₀ := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm₀)
    have ht₀ := L.pow.ne_zero _ _ hn₀
    have h1 := L.pow.hasDerivAt_comp_div hm₀ (f := fun z => g*z) (by simpa using (hasDerivAt_id t).const_mul g)
    have h2 := L.pow.hasDerivAt_comp_div hn₀ (hasDerivAt_id t)
    have hd := (((hasDerivAt_id t).fun_mul (h1.fun_mul h2)).mul_const k⁻¹)
    simp only [id_eq, mul_one] at hd
    have he : HasDerivAt (fun z => z * (P.pow (g*z) m * P.pow z n) * k⁻¹) (P.pow (g*t) m * P.pow t n) t := by
      refine hd.congr_deriv ?_
      field_simp [hg₀,ht₀,hk]
      dsimp [k]
      ring
    simpa [result,evalWithPowers,Function.update,L.pow.pow_neg_one,g,m,n,k] using he

theorem rubiExtension01_01_02WeightedMonomial_holds_real :
    rubiExtension01_01_02WeightedMonomial.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02WeightedMonomial_holds_complex :
    rubiExtension01_01_02WeightedMonomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.WeightedMonomial
