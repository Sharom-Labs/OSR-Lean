module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.RubiExtension.Toolkit.ProportionalPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Collect two proportional binomials without combining principal branches -/
namespace OSR.RubiExtension.CollectWeightedBinomialPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit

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
abbrev p := v "p"
abbrev q := v "q"
abbrev r := v "r"
abbrev ratio := mul (v "b") (inv (v "d"))
abbrev det := sub (mul (v "b") (v "c")) (mul (v "a") (v "d"))
abbrev weight := pwr (mul (v "g") x) (v "m")
abbrev body := mul weight (mul (pwr U p) (mul (pwr V q) (pwr W r)))
abbrev residual := mul weight (mul (pwr V (add q p)) (pwr W r))
abbrev result := mul (pwr ratio p) (v "I1")
abbrev conditions : List Condition := [.ne (v "d") (i 0), .or (.int p) (.gt ratio (i 0)), .eq det (i 0)]

def rubiExtension01_01_02CollectWeightedBinomialPole : CalculusRule where
  id := "integration.rubiExtension01_01_02CollectWeightedBinomialPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p", "q", "r"]
  priority := 899990
  description := "Merge proportional binomials with an integral exponent or positive scale"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P)
    (collect : ∀ {k u p q : K}, ((∃ j : ℤ, p = j) ∨ I.lt 0 k) →
      P.powDefined (k*u) p → P.powDefined u q → P.powDefined k p ∧ P.powDefined u (q+p) ∧
      P.pow (k*u) p * P.pow u q = P.pow k p * P.pow u (q+p)) :
    ReductionHoldsForAllExponents I P "x" conditions body result [("I1", residual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  have h := hF.2
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let pp := env "p"; let qq := env "q"; let rr := env "r"
  let u := a+b*t^2; let w := c+d*t^2; let z := e+f*t^2
  let k := b*d⁻¹
  have hd : d ≠ 0 := by simpa [exprValue,d] using hc.1.2.2
  have hdet : b*c-a*d = 0 := by simpa [exprValue,a,b,c,d] using hc.2.2.1.2.2
  have heq : u = k*w := by
    dsimp [u,k,w]
    field_simp [hd]
    linear_combination -hdet
  have hu : P.powDefined u pp := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,u,a,b,pp] using h.1.2.2
  have hv : P.powDefined w qq := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,w,c,d,qq] using h.2.1.2.2
  have hh : (∃ j : ℤ, pp = j) ∨ I.lt 0 k := by
    rcases hc.2.1 with h | h
    · exact Or.inl h.2
    · exact Or.inr (by simpa [exprValue,L.pow.pow_neg_one,k,b,d] using h.2.2)
  obtain ⟨hkpow, hw, hout⟩ := collect hh (heq ▸ hu) hv
  have hvp : TermIsDefined I P (Function.update env "x" t) (pwr V (add q p)) := by
    simpa [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two,w,c,d,pp,qq] using hw
  refine ⟨⟨⟨hF.1, hvp, h.2.2⟩, trivial⟩, ?_, ?_⟩
  · simp [TermIsDefined, exprValue, Expr.closed, assignmentWithIntegrals,L.pow.pow_neg_one,k,b,d,pp,hd,hkpow]
  · suffices P.pow k pp*(P.pow (env "g"*t) (env "m")*(P.pow w (qq+pp)*P.pow z rr)) =
        P.pow (env "g"*t) (env "m")*(P.pow u pp*(P.pow w qq*P.pow z rr)) by
      simpa [exprValue, assignmentWithIntegrals, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
        u,w,z,k,a,b,c,d,e,f,pp,qq,rr] using this
    rw [heq]
    calc
      _ = P.pow (env "g"*t) (env "m")*((P.pow k pp*P.pow w (qq+pp))*P.pow z rr) := by ring
      _ = _ := by rw [← hout]; ring

theorem rubiExtension01_01_02CollectWeightedBinomialPole_holds_real :
    rubiExtension01_01_02CollectWeightedBinomialPole.HoldsForAllExponents .real := extension_holds InterpretationLaws.real collect_proportional_powers_real

theorem rubiExtension01_01_02CollectWeightedBinomialPole_holds_complex :
    rubiExtension01_01_02CollectWeightedBinomialPole.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex collect_proportional_powers_complex)

end OSR.RubiExtension.CollectWeightedBinomialPole
