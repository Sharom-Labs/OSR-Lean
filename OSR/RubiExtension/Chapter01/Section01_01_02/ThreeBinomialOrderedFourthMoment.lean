module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import OSR.RubiExtension.Toolkit.ThreeRadicalOrderedFourth
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # The quartic moment on the ordered exterior chart -/
namespace OSR.RubiExtension.ThreeBinomialOrderedFourthMoment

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
abbrev quadU := add (v "a") (mul (v "b") (sq x))
abbrev quadV := add (v "c") (mul (v "d") (sq x))
abbrev quadW := add (v "e") (mul (v "f") (sq x))
abbrev delta := sub (mul (v "a") (v "f")) (mul (v "b") (v "e"))
abbrev theta := sub (mul (v "b") (v "c")) (mul (v "a") (v "d"))
abbrev gamma := sub (mul (v "c") (v "f")) (mul (v "d") (v "e"))
abbrev ell := mul theta (inv gamma)
abbrev characteristic := mul (v "b") (inv (mul (v "f") ell))
abbrev parameter := mul (v "a") (inv (mul (v "e") ell))
abbrev amplitude := Expr.app1 .arcsin (mul (mul (root ell) (root quadW)) (inv (root quadU)))
abbrev scale := root (mul (mul (i (-1)) (v "e")) theta)
abbrev sheetY := mul (mul (root quadU) (root quadV)) (root quadW)
abbrev minusHalf := mul (i (-1)) (inv (i 2))
abbrev body := mul (mul (mul (pwr x (i 4)) (pwr quadU minusHalf)) (pwr quadV minusHalf)) (pwr quadW minusHalf)
abbrev ellipticF (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, k])
abbrev ellipticE (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, k])
abbrev ellipticPi (n φ k : Expr) := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, k])
abbrev signX := mul x (inv (root (sq x)))
abbrev firstKindMoment := mul (mul signX (ellipticF amplitude parameter)) (inv scale)
abbrev thirdKindMoment := mul (mul signX (sub (mul (mul delta (inv (v "f"))) (ellipticPi characteristic amplitude parameter))
  (mul (v "a") (ellipticF amplitude parameter)))) (inv (mul (v "b") scale))
abbrev secondKindMoment := mul (mul signX (ellipticE amplitude parameter)) (inv (mul (mul delta (inv (mul (i (-1)) (v "e")))) scale))
abbrev c0 := mul (mul (v "b") (v "c")) (v "e")
abbrev c2 := add (mul (v "b") (add (mul (v "c") (v "f")) (mul (v "d") (v "e")))) (mul (mul (v "a") (v "d")) (v "f"))
abbrev result := mul (sub (sub (sub (mul (v "b") (mul (mul x sheetY) (inv quadU))) (mul c0 firstKindMoment))
  (mul c2 thirdKindMoment)) (mul (mul delta theta) secondKindMoment)) (inv (mul (mul (mul (i 2) (v "b")) (v "d")) (v "f")))
abbrev conditions : List Condition := [.gt (i 0) (v "e"), .ne (v "b") (i 0), .ne (v "d") (i 0), .gt delta (i 0), .gt theta (i 0)]

def rubiExtension01_01_02ThreeBinomialOrderedFourthMoment : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialOrderedFourthMoment"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 899999
  description := "Quartic moment with two ordered branch differences"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads : List HeadSemantics := [Heads.ellipticF,Heads.ellipticPi,Heads.ellipticE]

theorem rubiExtension01_01_02ThreeBinomialOrderedFourthMoment_holds_real :
    rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads .real := by
  refine ⟨by simp [rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi, Heads.ellipticE], fun E hE => ?_⟩
  have hFHead : E.Admits HeadSemantics.real [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads])
  have hPiHead : E.Admits HeadSemantics.real [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads])
  have hEHead : E.Admits HeadSemantics.real [Heads.ellipticE] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialOrderedFourthMoment.heads])
  let L := InterpretationLaws.realWithHeads E
  intro env hcs t hF
  simp only [rubiExtension01_01_02ThreeBinomialOrderedFourthMoment] at hcs hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  have hcnd := L.allConditionsHold_of_conditions hcs
  obtain ⟨he, hb, hd, hD, hT, -⟩ := hcnd
  have he' : e < 0 := by simpa [exprValue, e, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he.2.2
  have hb' : b ≠ 0 := by simpa [exprValue, b] using hb.2.2
  have hd' : d ≠ 0 := by simpa [exprValue, d] using hd.2.2
  have hD' : 0 < a*f-b*e := by
    simpa [delta,exprValue,a,b,e,f,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hD.2.2
  have hT' : 0 < b*c-a*d := by
    simpa [theta,exprValue,a,b,c,d,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hT.2.2
  have halfNot : ¬∃ j : ℤ, (-2⁻¹ : ℝ) = j := by
    rintro ⟨j,hj⟩
    have hh : (2*j : ℤ) = -1 := by exact_mod_cast (show 2*(j : ℝ) = -1 by rw [← hj]; norm_num)
    omega
  have nh (j : ℤ) : (-2⁻¹ : ℝ) ≠ j := fun h => halfNot ⟨j,h⟩
  have hpow (z : ℝ) (hz : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) (Function.update env "x" z) body) :
      ((PowerExtension.realWithHeads E).powDefined (a+b*z^2) (-2⁻¹) ∧
        (PowerExtension.realWithHeads E).powDefined (c+d*z^2) (-2⁻¹)) ∧
        (PowerExtension.realWithHeads E).powDefined (e+f*z^2) (-2⁻¹) := by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    exact ⟨⟨by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,a,b,nh] using hz.1.1.2.2.2,
      by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,c,d,nh] using hz.1.2.2.2⟩,
      by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,e,f,nh] using hz.2.2.2⟩
  have pos (u p : ℝ) (hp : ¬∃ j : ℤ, p = j) (h : (PowerExtension.realWithHeads E).powDefined u p) :
      0 < u := h.elim id fun hn => (hp hn.2).elim
  have heach := hF.mono fun z hz => by
    obtain ⟨⟨hu,hv⟩,hw⟩ := hpow z hz
    have hU := pos _ _ halfNot hu
    have hW := pos _ _ halfNot hw
    exact And.intro hU (And.intro hW (And.intro (pos _ _ halfNot hv) (OSR.RubiExtension.Toolkit.real_three_radical_ordered_fourth
      he' hb' hd' hD' hT' hU (pos _ _ halfNot hv) hW)))
  let hFMeaning := EllipticFHeadHasItsMeaning.real hFHead
  let hEMeaning := EllipticEHeadHasItsMeaning.real hEHead
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hU,hW,hV,hG,hL,hf,hz,hw₀,hw₁,hPi,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have harg := And.intro hw₀.le hw₁.le
    have piDom := fun n φ k => (ReadsPi.real hPiHead n φ k).2
    have fDom := hFMeaning.dom
    have eDom := hEMeaning.dom
    simp only [FieldInterpretation.withHeadInterpretation] at piDom fDom eDom
    have norm (z : ℝ) (hz : 0 < z) : 0 ≤ z ∧ Real.sqrt z ≠ 0 := ⟨hz.le, (Real.sqrt_pos.mpr hz).ne'⟩
    obtain ⟨hU₀,nU⟩ := norm _ hU
    obtain ⟨hL₀,nL⟩ := norm _ hL
    have hV' := hV.le
    have hW' := hW.le
    have ⟨hS,nS⟩ := norm _ (mul_pos (neg_pos.mpr he') hT')
    have nG := hG.ne'
    have nl := hL.ne'
    have nf := hf.ne'
    have ne := he'.ne
    have nx := (norm _ (sq_pos_of_ne_zero hz)).2
    have hg := hPi.1
    have hEd : RealEllipticEDomain _ _ := Or.inr hg
    have na := hU.ne'
    have nD := hD'.ne'
    simp [a,b,c,d,e,f,div_eq_mul_inv] at harg hPi hg hEd na nD hd' hU₀ nU hW' hV' hL₀ nL hS nS nG nl nf ne hb'
    simp [result, sheetY, signX, firstKindMoment, secondKindMoment, thirdKindMoment, c0,c2, amplitude, scale, parameter, characteristic, delta, theta, gamma, ell, TermIsDefined, exprValue,
      Function.update, L.pow.pow_two, L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, piDom, fDom, eDom, a,b,c,d,e,f, hW',hV',hU₀,nU,hL₀,nL,hS,nS,nG,nl,nf,ne,hb',
      nx,sq_nonneg z,harg,hPi,hg,hEd,na,nD,hd',intValue_real_two,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    have piVal := fun n φ k => (ReadsPi.real hPiHead n φ k).1
    have fVal := hFMeaning.val
    have eVal := hEMeaning.val
    simp only [FieldInterpretation.withHeadInterpretation] at piVal fVal eVal
    convert hd using 1
    · funext z
      simp [result, sheetY, signX, firstKindMoment,secondKindMoment,thirdKindMoment,c0,c2, characteristic, amplitude, parameter, scale, delta,theta,gamma,ell, evalWithPowers,
        evalArgumentsWithPowers, Function.update, L.pow.pow_two,L.pow.pow_neg_one,piVal,fVal,eVal,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
    · obtain ⟨⟨hu,hv⟩,hw⟩ := hpow t hF.self_of_nhds
      have hp (u : ℝ) (h : 0 < u) :
          (PowerExtension.realWithHeads E).pow u (-2⁻¹) = (Real.sqrt u)⁻¹ := by
        have heq : (2⁻¹+((-1 : ℤ) : ℝ)) = -2⁻¹ := by norm_num
        rw [← heq, L.pow.pow_add_int _ _ _ h.ne', L.pow_half _ h.ne', zpow_neg_one]
        change Real.sqrt u * u⁻¹ = _
        field_simp [h.ne', (Real.sqrt_pos.mpr h).ne']
        exact Real.sq_sqrt h.le
      have hp4 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 4 = u^4 := by
        simpa using L.pow.pow_int u 4
      simp [body,minusHalf,evalWithPowers,exprValue,Expr.closed,Function.update,
        L.pow.pow_two,L.pow.pow_neg_one,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
      change (PowerExtension.realWithHeads E).pow t 4 *
        (PowerExtension.realWithHeads E).pow (a+b*t^2) (-2⁻¹) *
        (PowerExtension.realWithHeads E).pow (c+d*t^2) (-2⁻¹) *
        (PowerExtension.realWithHeads E).pow (e+f*t^2) (-2⁻¹) = _
      rw [hp4, hp _ (pos _ _ halfNot hu), hp _ (pos _ _ halfNot hv), hp _ (pos _ _ halfNot hw)]
      simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

end OSR.RubiExtension.ThreeBinomialOrderedFourthMoment
