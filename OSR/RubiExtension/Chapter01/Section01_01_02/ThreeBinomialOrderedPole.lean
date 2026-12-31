module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticPi
import OSR.RubiExtension.Toolkit.ThreeRadicalOrderedPole
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.Elliptic
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! # The three-radical third-kind term outside a real branch endpoint -/
namespace OSR.RubiExtension.ThreeBinomialOrderedPole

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
abbrev delta := sub (mul (v "a") (v "f")) (mul (v "b") (v "e"))
abbrev theta := sub (mul (v "b") (v "c")) (mul (v "a") (v "d"))
abbrev gamma := sub (mul (v "c") (v "f")) (mul (v "d") (v "e"))
abbrev ell := mul theta (inv gamma)
abbrev characteristic := mul (v "b") (inv (mul (v "f") ell))
abbrev parameter := mul (v "a") (inv (mul (v "e") ell))
abbrev amplitude := Expr.app1 .arcsin (mul (mul (root ell) (root W)) (inv (root U)))
abbrev scale := mul (v "b") (root (mul (mul (i (-1)) (v "e")) theta))
abbrev body := mul (sq x) (inv (mul (mul (root U) (root V)) (root W)))
abbrev ellipticF (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, k])
abbrev ellipticPi (n φ k : Expr) := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, k])
abbrev result := mul (mul (mul x (inv (root (sq x))))
  (sub (mul (mul delta (inv (v "f"))) (ellipticPi characteristic amplitude parameter))
    (mul (v "a") (ellipticF amplitude parameter)))) (inv scale)
abbrev conditions : List Condition := [.gt (i 0) (v "e"), .ne (v "b") (i 0), .gt delta (i 0), .gt theta (i 0)]

def rubiExtension01_01_02ThreeBinomialOrderedPole : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialOrderedPole"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900025
  description := "Third-kind primitive with two ordered branch differences"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialOrderedPole.heads : List HeadSemantics := [Heads.ellipticF,Heads.ellipticPi]

theorem rubiExtension01_01_02ThreeBinomialOrderedPole_holds_real :
    rubiExtension01_01_02ThreeBinomialOrderedPole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialOrderedPole.heads .real := by
  refine ⟨by simp [rubiExtension01_01_02ThreeBinomialOrderedPole.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have hFHead : E.Admits HeadSemantics.real [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialOrderedPole.heads])
  have hPiHead : E.Admits HeadSemantics.real [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialOrderedPole.heads])
  let L := InterpretationLaws.realWithHeads E
  intro env hcs t hF
  simp only [rubiExtension01_01_02ThreeBinomialOrderedPole] at hcs hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  have hcnd := L.allConditionsHold_of_conditions hcs
  obtain ⟨he, hb, hD, hT, -⟩ := hcnd
  have he' : e < 0 := by simpa [exprValue, e, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he.2.2
  have hb' : b ≠ 0 := by simpa [exprValue, b] using hb.2.2
  have hD' : 0 < a*f-b*e := by
    simpa [delta,exprValue,a,b,e,f,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hD.2.2
  have hT' : 0 < b*c-a*d := by
    simpa [theta,exprValue,a,b,c,d,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hT.2.2
  have pos (z : ℝ) (h : Real.sqrt z ≠ 0) : 0 < z :=
    Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.symm)
  have heach := hF.mono fun z hz => by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    have hn : Real.sqrt (a+b*z^2)*Real.sqrt (c+d*z^2)*Real.sqrt (e+f*z^2) ≠ 0 := by
      simpa [exprValue, Function.update, L.pow.pow_two, a,b,c,d,e,f, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hz.2.2 (by decide)
    have hW := pos _ (right_ne_zero_of_mul hn)
    have hU := pos _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    exact And.intro hU (And.intro hW (OSR.RubiExtension.Toolkit.real_three_radical_ordered_pole
      he' hb' hD' hT' hU (pos _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))) hW))
  let hFMeaning := EllipticFHeadHasItsMeaning.real hFHead
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hU,hW,hG,hL,hf,hz,hw₀,hw₁,hPi,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have harg := And.intro hw₀.le hw₁.le
    have piDom := fun n φ k => (ReadsPi.real hPiHead n φ k).2
    have fDom := hFMeaning.dom
    simp only [FieldInterpretation.withHeadInterpretation] at piDom fDom
    have norm (z : ℝ) (hz : 0 < z) : 0 ≤ z ∧ Real.sqrt z ≠ 0 := ⟨hz.le, (Real.sqrt_pos.mpr hz).ne'⟩
    obtain ⟨hU₀,nU⟩ := norm _ hU
    obtain ⟨hL₀,nL⟩ := norm _ hL
    have hW' := hW.le
    have ⟨hS,nS⟩ := norm _ (mul_pos (neg_pos.mpr he') hT')
    have nG := hG.ne'
    have nl := hL.ne'
    have nf := hf.ne'
    have ne := he'.ne
    have nx := (norm _ (sq_pos_of_ne_zero hz)).2
    have hg := hPi.1
    simp [a,b,c,d,e,f,div_eq_mul_inv] at harg hPi hg hU₀ nU hW' hL₀ nL hS nS nG nl nf ne hb'
    simp [result, amplitude, scale, parameter, characteristic, delta, theta, gamma, ell, TermIsDefined, exprValue,
      Function.update, L.pow.pow_two, L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, piDom, fDom, a,b,c,d,e,f, hW',hU₀,nU,hL₀,nL,hS,nS,nG,nl,nf,ne,hb',
      nx,sq_nonneg z,harg,hPi,hg,intValue_real_two,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
  · obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    have piVal := fun n φ k => (ReadsPi.real hPiHead n φ k).1
    have fVal := hFMeaning.val
    simp only [FieldInterpretation.withHeadInterpretation] at piVal fVal
    convert hd using 1
    · funext z
      simp [result, characteristic, amplitude, parameter, scale, delta,theta,gamma,ell, evalWithPowers,
        evalArgumentsWithPowers, Function.update, L.pow.pow_two,L.pow.pow_neg_one,piVal,fVal,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
    · simp [body,evalWithPowers,Function.update,L.pow.pow_two,L.pow.pow_neg_one,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]

end OSR.RubiExtension.ThreeBinomialOrderedPole
