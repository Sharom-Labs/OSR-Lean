module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticPi
import OSR.RubiExtension.Toolkit.ThreeRadicalExteriorPole
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! # The three-radical third-kind term outside a real branch endpoint -/
namespace OSR.RubiExtension.ThreeBinomialExteriorPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev pwr := Expr.pow
abbrev sq (t : Expr) := pwr t (i 2)
abbrev inv (t : Expr) := pwr t (i (-1))
abbrev root (t : Expr) := Expr.app2 .root t (i 2)
abbrev U := add (v "a") (mul (v "b") (sq x))
abbrev V := add (v "c") (mul (v "d") (sq x))
abbrev W := add (v "e") (mul (v "f") (sq x))
abbrev leftScale := sub (v "f") (mul (v "e") (mul (v "b") (inv (v "a"))))
abbrev rightScale := sub (v "f") (mul (v "e") (mul (v "d") (inv (v "c"))))
abbrev characteristic := mul leftScale (inv (v "f"))
abbrev parameter := mul leftScale (inv rightScale)
abbrev amplitude := Expr.app1 .arcsin (mul (root W) (inv (mul (root leftScale) x)))
abbrev scale := mul (mul (root (v "a")) (root (v "c"))) (root rightScale)
abbrev body := mul (sq x) (inv (mul (mul (root U) (root V)) (root W)))
abbrev ellipticPi (n φ k : Expr) := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, k])
abbrev result := mul (mul (mul (mul (i (-1)) (v "e")) (inv (v "f")))
  (ellipticPi characteristic amplitude parameter)) (inv scale)
abbrev conditions : List Condition := [.gt (v "a") (i 0), .gt (v "c") (i 0), .gt (i 0) (v "e")]

def rubiExtension01_01_02ThreeBinomialExteriorPole : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialExteriorPole"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900024
  description := "Third-kind primitive for two positive intercepts and one negative intercept"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialExteriorPole.heads : List HeadSemantics := [Heads.ellipticPi]

theorem rubiExtension01_01_02ThreeBinomialExteriorPole_holds_real :
    rubiExtension01_01_02ThreeBinomialExteriorPole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialExteriorPole.heads .real := by
  refine ⟨by simp [rubiExtension01_01_02ThreeBinomialExteriorPole.heads, AllHeadsHaveMeaning, Heads.ellipticPi], fun E hE => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  intro env hcs t hF
  simp only [rubiExtension01_01_02ThreeBinomialExteriorPole] at hcs hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  have hcnd := L.allConditionsHold_of_conditions hcs
  obtain ⟨ha, hc, he, -⟩ := hcnd
  have ha' : 0 < a := by simpa [exprValue, a, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using ha.2.2
  have hc' : 0 < c := by simpa [exprValue, c, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc.2.2
  have he' : e < 0 := by simpa [exprValue, e, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he.2.2
  have pos (z : ℝ) (h : Real.sqrt z ≠ 0) : 0 < z :=
    Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.symm)
  have heach := hF.mono fun z hz => by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    have hn : Real.sqrt (a+b*z^2)*Real.sqrt (c+d*z^2)*Real.sqrt (e+f*z^2) ≠ 0 := by
      simpa [exprValue, Function.update, L.pow.pow_two, a,b,c,d,e,f, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hz.2.2 (by decide)
    have hW := pos _ (right_ne_zero_of_mul hn)
    exact And.intro hW (OSR.RubiExtension.Toolkit.real_three_radical_exterior_pole ha' hc' he'
      (pos _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
      (pos _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))) hW)
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hW,hL,hM,hf,hz,hw₀,hw₁,hPi,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have harg : -1 ≤ Real.sqrt (e+f*z^2)/(Real.sqrt (f-e*(b/a))*z) ∧
        Real.sqrt (e+f*z^2)/(Real.sqrt (f-e*(b/a))*z) ≤ 1 := ⟨hw₀.le,hw₁.le⟩
    have piDom := fun n φ k => (ReadsPi.real hE n φ k).2
    simp only [FieldInterpretation.withHeadInterpretation] at piDom
    have norm (z : ℝ) (hz : 0 < z) : 0 ≤ z ∧ Real.sqrt z ≠ 0 := ⟨hz.le, (Real.sqrt_pos.mpr hz).ne'⟩
    obtain ⟨ha₀,na⟩ := norm a ha'; obtain ⟨hc₀,nc⟩ := norm c hc'
    obtain ⟨hL₀,nL⟩ := norm _ hL; obtain ⟨hM₀,nM⟩ := norm _ hM
    have nzM : f-e*(d/c) ≠ 0 := hM.ne'
    simp only [a,b,c,d,e,f,div_eq_mul_inv] at nzM
    simp [a,b,c,d,e,f,div_eq_mul_inv] at hL₀ nL hM₀ nM harg hPi
    have hW' := hW.le
    simp only [a,c,e,f] at ha₀ hc₀ na nc hW' hf ha' hc'
    simp [result, amplitude, scale, parameter, characteristic, leftScale, rightScale, TermIsDefined, exprValue,
      Function.update, L.pow.pow_two, L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, piDom, a,c,e,f, hW', ha₀, hc₀, na,nc,hL₀,nL,hM₀,nM,
      ha'.ne',hc'.ne',hf.ne',nzM,hz,harg,hPi,intValue_real_two, b,d,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
  · obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    have piVal := fun n φ k => (ReadsPi.real hE n φ k).1
    simp only [FieldInterpretation.withHeadInterpretation] at piVal
    convert hd using 1
    · funext z
      simp [result, characteristic, amplitude, parameter, scale, leftScale,rightScale, evalWithPowers,
        evalArgumentsWithPowers, Function.update, L.pow.pow_two,L.pow.pow_neg_one,piVal,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
    · simp [body,evalWithPowers,Function.update,L.pow.pow_two,L.pow.pow_neg_one,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]

end OSR.RubiExtension.ThreeBinomialExteriorPole
