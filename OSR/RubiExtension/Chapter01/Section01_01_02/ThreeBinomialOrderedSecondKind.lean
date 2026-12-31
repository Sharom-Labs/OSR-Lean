module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticE
import OSR.RubiExtension.Toolkit.ThreeRadicalOrderedPole
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Elliptic
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! # The three-radical second kind outside a real branch endpoint -/
namespace OSR.RubiExtension.ThreeBinomialOrderedSecondKind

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
abbrev parameter := mul (v "a") (inv (mul (v "e") ell))
abbrev amplitude := Expr.app1 .arcsin (mul (mul (root ell) (root W)) (inv (root U)))
abbrev scale := mul (mul delta (inv (mul (i (-1)) (v "e"))))
  (root (mul (mul (i (-1)) (v "e")) theta))
abbrev half := inv (i 2)
abbrev minusHalf := mul (i (-1)) half
abbrev minusThreeHalves := mul (i (-3)) half
abbrev body := mul (mul (mul (sq x) (pwr U minusThreeHalves)) (pwr V minusHalf)) (pwr W minusHalf)
abbrev ellipticE (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, k])
abbrev result := mul (mul (mul x (inv (root (sq x)))) (ellipticE amplitude parameter)) (inv scale)
abbrev conditions : List Condition := [.gt (i 0) (v "e"), .gt delta (i 0), .gt theta (i 0)]

def rubiExtension01_01_02ThreeBinomialOrderedSecondKind : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialOrderedSecondKind"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900027
  description := "Second-kind primitive with two ordered branch differences"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialOrderedSecondKind.heads : List HeadSemantics := [Heads.ellipticE]

theorem rubiExtension01_01_02ThreeBinomialOrderedSecondKind_holds_real :
    rubiExtension01_01_02ThreeBinomialOrderedSecondKind.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialOrderedSecondKind.heads .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  intro env hcs t hF
  simp only [rubiExtension01_01_02ThreeBinomialOrderedSecondKind] at hcs hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  have hcnd := L.allConditionsHold_of_conditions hcs
  obtain ⟨he, hD, hT, -⟩ := hcnd
  have he' : e < 0 := by simpa [exprValue, e, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he.2.2
  have hD' : 0 < a*f-b*e := by
    simpa [delta,exprValue,a,b,e,f,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hD.2.2
  have hT' : 0 < b*c-a*d := by
    simpa [theta,exprValue,a,b,c,d,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation] using hT.2.2
  have halfNot : ¬∃ j : ℤ, (-2⁻¹ : ℝ) = j := by
    rintro ⟨j,hj⟩
    have hh : (2*j : ℤ) = -1 := by exact_mod_cast (show 2*(j : ℝ) = -1 by rw [← hj]; norm_num)
    omega
  have threeNot : ¬∃ j : ℤ, (-(3*2⁻¹) : ℝ) = j := by
    rintro ⟨j,hj⟩
    have hh : (2*j : ℤ) = -3 := by exact_mod_cast (show 2*(j : ℝ) = -3 by rw [← hj]; norm_num)
    omega
  have nh (j : ℤ) : (-2⁻¹ : ℝ) ≠ j := fun h => halfNot ⟨j,h⟩
  have nt (j : ℤ) : (-(3*2⁻¹) : ℝ) ≠ j := fun h => threeNot ⟨j,h⟩
  have hpow (z : ℝ) (hz : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) (Function.update env "x" z) body) :
      ((PowerExtension.realWithHeads E).powDefined (a+b*z^2) (-(3*2⁻¹)) ∧
        (PowerExtension.realWithHeads E).powDefined (c+d*z^2) (-2⁻¹)) ∧
        (PowerExtension.realWithHeads E).powDefined (e+f*z^2) (-2⁻¹) := by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    exact ⟨⟨by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,a,b,nt] using hz.1.1.2.2.2,
      by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,c,d,nh] using hz.1.2.2.2⟩,
      by simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,L.pow.pow_neg_one,e,f,nh] using hz.2.2.2⟩
  have pos (u p : ℝ) (hp : ¬∃ j : ℤ, p = j) (h : (PowerExtension.realWithHeads E).powDefined u p) :
      0 < u := h.elim id fun hn => (hp hn.2).elim
  have heach := hF.mono fun z hz => by
    obtain ⟨⟨hu,hv⟩,hw⟩ := hpow z hz
    have hU := pos _ _ threeNot hu
    have hW := pos _ _ halfNot hw
    exact And.intro hU (And.intro hW (OSR.RubiExtension.Toolkit.real_three_radical_ordered_chart
      he' hD' hT' hU (pos _ _ halfNot hv) hW))
  let hEMeaning := EllipticEHeadHasItsMeaning.real hE
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hU,hW,hG,hL,_,hz,hw₀,hw₁,hPi,_,_,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have harg := And.intro hw₀.le hw₁.le
    have eDom := hEMeaning.dom
    simp only [FieldInterpretation.withHeadInterpretation] at eDom
    have norm (z : ℝ) (hz : 0 < z) : 0 ≤ z ∧ Real.sqrt z ≠ 0 := ⟨hz.le, (Real.sqrt_pos.mpr hz).ne'⟩
    obtain ⟨hU₀,nU⟩ := norm _ hU
    obtain ⟨hL₀,nL⟩ := norm _ hL
    have hW' := hW.le
    have ⟨hS,nS⟩ := norm _ (mul_pos (neg_pos.mpr he') hT')
    have nG := hG.ne'
    have nl := hL.ne'
    have ne := he'.ne
    have nx := (norm _ (sq_pos_of_ne_zero hz)).2
    have hg : RealEllipticEDomain _ _ := Or.inr hPi.1
    have nD := hD'.ne'
    simp [a,b,c,d,e,f,div_eq_mul_inv] at harg hg nD hU₀ nU hW' hL₀ nL hS nS nG nl ne
    simp [result, amplitude, scale, parameter, delta, theta, gamma, ell, TermIsDefined, exprValue,
      Function.update, L.pow.pow_two, L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, eDom, a,b,c,d,e,f, hW',hU₀,nU,hL₀,nL,hS,nS,nG,nl,ne,
      nx,sq_nonneg z,harg,hg,nD,intValue_real_two,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hd,_⟩ := heach.self_of_nhds
    have eVal := hEMeaning.val
    simp only [FieldInterpretation.withHeadInterpretation] at eVal
    convert hd using 1
    · funext z
      simp [result, amplitude, parameter, scale, delta, theta,gamma,ell, evalWithPowers,
        evalArgumentsWithPowers, Function.update, L.pow.pow_two,L.pow.pow_neg_one,eVal,a,b,c,d,e,f,div_eq_mul_inv,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
    · obtain ⟨⟨hu,hv⟩,hw⟩ := hpow t hF.self_of_nhds
      have gp (u : ℝ) (h : 0 < u) (j : ℤ) :
          (PowerExtension.realWithHeads E).pow u (2⁻¹+(j : ℝ)) = Real.sqrt u * u^j := by
        rw [L.pow.pow_add_int _ _ _ h.ne', L.pow_half _ h.ne']
        rfl
      have nu := pos _ _ threeNot hu
      have nv := pos _ _ halfNot hv
      have nw := pos _ _ halfNot hw
      have hp := gp (a+b*t^2) nu (-2)
      have hq := gp (c+d*t^2) nv (-1)
      have hr := gp (e+f*t^2) nw (-1)
      rw [show (2⁻¹+((-2 : ℤ) : ℝ)) = -(3*2⁻¹) by norm_num, zpow_neg, zpow_ofNat] at hp
      rw [show (2⁻¹+((-1 : ℤ) : ℝ)) = -2⁻¹ by norm_num, zpow_neg_one] at hq hr
      simp [body,minusHalf,minusThreeHalves,half,evalWithPowers,exprValue,Expr.closed,Function.update,
        L.pow.pow_two,L.pow.pow_neg_one,intValue_real_two,FieldInterpretation.real,FieldInterpretation.withHeadInterpretation]
      change t^2 * (PowerExtension.realWithHeads E).pow (a+b*t^2) (-(3*2⁻¹)) *
        (PowerExtension.realWithHeads E).pow (c+d*t^2) (-2⁻¹) *
        (PowerExtension.realWithHeads E).pow (e+f*t^2) (-2⁻¹) = _
      rw [hp,hq,hr]
      have su := Real.sq_sqrt nu.le
      have sv := Real.sq_sqrt nv.le
      have sw := Real.sq_sqrt nw.le
      have ru := (Real.sqrt_pos.mpr nu).ne'
      have rv := (Real.sqrt_pos.mpr nv).ne'
      have rw' := (Real.sqrt_pos.mpr nw).ne'
      generalize Real.sqrt (a+b*t^2) = A at su ru ⊢
      generalize Real.sqrt (c+d*t^2) = B at sv rv ⊢
      generalize Real.sqrt (e+f*t^2) = C at sw rw' ⊢
      rw [← su, ← sv, ← sw]
      field_simp [ru,rv,rw']

end OSR.RubiExtension.ThreeBinomialOrderedSecondKind
