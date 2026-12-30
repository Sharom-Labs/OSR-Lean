module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticE
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Toolkit.ThreeRadicalDomains
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.Elliptic
import OSR.Toolkit.SqrtRatioCut
import OSR.Toolkit.SlitRoots
import OSR.SymbolicDerivative.ComplexInverseFunctions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Second kind for three positive-intercept quadratic radicals -/
namespace OSR.RubiExtension.ThreeBinomialSecondKind

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

abbrev v := Expr.var
abbrev i := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev root (t : Expr) := Expr.app2 .root t (i 2)
abbrev pwr := Expr.pow
abbrev sq (t : Expr) := pwr t (i 2)
abbrev inv (t : Expr) := pwr t (i (-1))
abbrev x := v "x"
abbrev U := add (v "a") (mul (v "b") (sq x))
abbrev V := add (v "c") (mul (v "d") (sq x))
abbrev W := add (v "e") (mul (v "f") (sq x))
abbrev α := mul (v "b") (inv (v "a"))
abbrev β := mul (v "d") (inv (v "c"))
abbrev γ := mul (v "f") (inv (v "e"))
abbrev gap := sub γ α
abbrev parameter := mul (sub γ β) (inv gap)
abbrev amplitude := Expr.app1 .arcsin (mul (mul (root gap) x) (inv (root (add (i 1) (mul γ (sq x))))))
abbrev scale := mul (mul (mul (root gap) (root (v "a"))) (root (v "c"))) (root (v "e"))
abbrev half := inv (i 2)
abbrev minusHalf := mul (i (-1)) half
abbrev minusThreeHalves := mul (i (-3)) half
abbrev body := mul (mul (pwr U minusHalf) (pwr V half)) (pwr W minusThreeHalves)
abbrev ellipticE (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, k])
abbrev ratio := mul (v "c") (inv (v "e"))
abbrev result := mul ratio (mul (ellipticE amplitude parameter) (inv scale))
abbrev conditions : List Condition := [.gt (v "a") (i 0), .gt (v "c") (i 0), .gt (v "e") (i 0),
  .gt γ α, .or (.gt β (i 0)) (.ge (i 0) β)]

/-- Positive intercepts and the ordering of the normalized slopes give an
arcsine amplitude signed by `x`. No local sign factor appears in the result. -/
def rubiExtension01_01_02ThreeBinomialSecondKind : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialSecondKind"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900021
  description := "Second-kind primitive for three quadratic radicals with positive intercepts"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialSecondKind.heads : List HeadSemantics := [Heads.ellipticE]

private theorem second_kind_of_chart {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F : K → K → K} {Domain : K → K → Prop}
    (H : EllipticEHeadHasItsMeaning I F Domain)
    (chart : ∀ (a b c d e f t : K),
      I.lt 0 a → I.lt 0 c → I.lt 0 e → I.lt (b/a) (f/e) → (I.lt 0 (d/c) ∨ I.lt (d/c) 0 ∨ d/c = 0) →
      I.rootDefined (a+b*t^2) 2 → I.rootDefined (c+d*t^2) 2 → I.rootDefined (e+f*t^2) 2 →
      I.root (a+b*t^2) 2 * I.root (c+d*t^2) 2 * I.root (e+f*t^2) 2 * (e+f*t^2) ≠ 0 →
      let s (u : K) := I.root u 2
      let k := (f/e-d/c)/(f/e-b/a)
      let w (z : K) := s (f/e-b/a)*z/s (1+(f/e)*z^2)
      I.rootDefined (f/e-b/a) 2 ∧ I.rootDefined (1+(f/e)*t^2) 2 ∧ s (1+(f/e)*t^2) ≠ 0 ∧
      I.fnDefined .arcsin (w t) ∧ Domain (I.fn .arcsin (w t)) k ∧
      s (f/e-b/a)*s a*s c*s e ≠ 0 ∧ f/e-b/a ≠ 0 ∧
      HasDerivAt (fun z => (c/e) * (F (I.fn .arcsin (w z)) k/(s (f/e-b/a)*s a*s c*s e)))
        ((c+d*t^2)/(s (a+b*t^2)*s (c+d*t^2)*s (e+f*t^2)*(e+f*t^2))) t) :
    AntiderivativeHoldsForAllExponents I P "x" conditions body result := by
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let s (u : K) := I.root u 2
  let k := (f/e-d/c)/(f/e-b/a)
  let w (z : K) := s (f/e-b/a)*z/s (1+(f/e)*z^2)
  have hc := L.allConditionsHold_of_conditions hcs
  obtain ⟨ha, hc', he, ho, hb, -⟩ := hc
  have ha' : I.lt 0 a := by simpa [exprValue] using ha.2.2
  have hc₀ : I.lt 0 c := by simpa [exprValue] using hc'.2.2
  have he' : I.lt 0 e := by simpa [exprValue] using he.2.2
  have horder : I.lt (b/a) (f/e) := by
    simpa [exprValue, L.pow.pow_neg_one, a,b,e,f, div_eq_mul_inv] using ho.2.2
  have hβ : I.lt 0 (d/c) ∨ I.lt (d/c) 0 ∨ d/c = 0 := by
    rcases hb with h | h
    · exact Or.inl (by simpa [exprValue, L.pow.pow_neg_one, c,d, div_eq_mul_inv] using h.2.2)
    · exact Or.inr (by simpa [exprValue, L.pow.pow_neg_one, c,d, div_eq_mul_inv] using h.2.2)
  obtain ⟨haR,haN⟩ := L.root_of_pos a ha'
  obtain ⟨hcR,hcN⟩ := L.root_of_pos c hc₀
  obtain ⟨heR,heN⟩ := L.root_of_pos e he'
  have notInt (j : ℤ) (hj : j % 2 = 1) (n : ℤ) : (j : K)*2⁻¹ ≠ (n : K) := by
    intro h
    have h' : (j : K) = 2*(n : K) := by
      field_simp at h
      linear_combination h
    have h'' : j = 2*n := by exact_mod_cast h'
    omega
  have hnU (n : ℤ) : (-2⁻¹ : K) ≠ n := by simpa using notInt (-1) (by decide) n
  have hnV (n : ℤ) : (2⁻¹ : K) ≠ n := by simpa using notInt 1 (by decide) n
  have hnW (n : ℤ) : (-(3*2⁻¹) : K) ≠ n := by simpa using notInt (-3) (by decide) n
  have hpow (z : K) (hz : DefinedWithPowers I P (Function.update env "x" z) body) :
      (P.powDefined (a+b*z^2) (-2⁻¹) ∧ P.powDefined (c+d*z^2) (2⁻¹)) ∧
        P.powDefined (e+f*z^2) (-(3*2⁻¹)) := by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    simpa [body, minusHalf, half, minusThreeHalves, TermIsDefined, exprValue, Function.update,
      L.pow.pow_two, L.pow.pow_neg_one, a,b,c,d,e,f, hnU,hnV,hnW] using hz
  have heach := hF.mono fun z hz => by
    obtain ⟨⟨hU,hV⟩,hW⟩ := hpow z hz
    have hU' := L.root_of_half _ _ 0 hU (by push_cast; ring)
    have hV' := L.root_of_half _ _ 1 hV (by push_cast; field_simp; norm_num)
    have hW' := L.root_of_half _ _ (-1) hW (by push_cast; field_simp; norm_num)
    have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (L.root_ne_zero hU' (L.pow.ne_zero _ _ hU))
      (L.root_ne_zero hV' (L.pow.ne_zero _ _ hV))) (L.root_ne_zero hW' (L.pow.ne_zero _ _ hW)))
      (L.pow.ne_zero _ _ hW)
    exact chart a b c d e f z ha' hc₀ he' horder hβ hU' hV' hW' hn
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hg,hC,hCn,hw,hD,hs,hn,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [a,b,c,d,e,f,s,w,k,div_eq_mul_inv] at hg hC hCn hw hD hs hn haR haN hcR hcN heR heN
    simp [result, ratio, amplitude, scale, parameter, gap, TermIsDefined, exprValue, Function.update, L.pow.pow_two,
      L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      H.dom, hg,hC,hCn,hw,hD,hs,hn,haR,haN,hcR,hcN,heR,heN]
  · obtain ⟨_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    convert hd using 1
    · funext z
      simp [result, ratio, amplitude, parameter, scale, gap, evalWithPowers, evalArgumentsWithPowers, Function.update, L.pow.pow_two,
        L.pow.pow_neg_one, H.val, s, w, k, a,b,c,d,e,f,div_eq_mul_inv]
    · obtain ⟨⟨hU,hV⟩,hW⟩ := hpow t hF.self_of_nhds
      have u₀ := L.pow.ne_zero _ _ hU
      have v₀ := L.pow.ne_zero _ _ hV
      have w₀ := L.pow.ne_zero _ _ hW
      have uD := L.root_of_half _ _ 0 hU (by push_cast; ring)
      have vD := L.root_of_half _ _ 1 hV (by push_cast; field_simp; norm_num)
      have wD := L.root_of_half _ _ (-1) hW (by push_cast; field_simp; norm_num)
      have part (y : K) (hy : y ≠ 0) (j : ℤ) : P.pow y (2⁻¹+j) = s y * y^j := by
        rw [L.pow.pow_add_int _ _ _ hy, L.pow_half _ hy]
      have eu : (2 : K)⁻¹ + ((-1 : ℤ) : K) = -2⁻¹ := by push_cast; field_simp; norm_num
      have ew : (2 : K)⁻¹ + ((-2 : ℤ) : K) = -(3*2⁻¹) := by push_cast; field_simp; norm_num
      have pU := part (a+b*t^2) u₀ (-1)
      have pW := part (e+f*t^2) w₀ (-2)
      rw [eu, zpow_neg_one] at pU
      rw [ew, zpow_neg, zpow_ofNat] at pW
      simp [body, minusHalf, half, minusThreeHalves, evalWithPowers, Function.update, L.pow.pow_two,
        L.pow.pow_neg_one,a,b,c,d,e,f]
      change P.pow (a+b*t^2) (-2⁻¹)*P.pow (c+d*t^2) (2⁻¹)*P.pow (e+f*t^2) (-(3*2⁻¹)) = _
      rw [pU,pW,L.pow_half _ v₀]
      have hsU : s (a+b*t^2)^2 = a+b*t^2 := L.root_sq _ uD
      have hsV : s (c+d*t^2)^2 = c+d*t^2 := L.root_sq _ vD
      have hsW : s (e+f*t^2)^2 = e+f*t^2 := L.root_sq _ wD
      have hnU := L.root_ne_zero uD u₀
      have hnV := L.root_ne_zero vD v₀
      have hnW := L.root_ne_zero wD w₀
      change s (a+b*t^2)*(a+b*t^2)⁻¹*s (c+d*t^2)*(s (e+f*t^2)*((e+f*t^2)^2)⁻¹) =
        (c+d*t^2)/(s (a+b*t^2)*s (c+d*t^2)*s (e+f*t^2)*(e+f*t^2))
      generalize s (a+b*t^2) = A at hnU hsU ⊢
      generalize s (c+d*t^2) = B at hnV hsV ⊢
      generalize s (e+f*t^2) = C at hnW hsW ⊢
      rw [← hsU, ← hsV, ← hsW]
      field_simp [hnU,hnV,hnW]

theorem rubiExtension01_01_02ThreeBinomialSecondKind_holds_real :
    rubiExtension01_01_02ThreeBinomialSecondKind.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialSecondKind.heads .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine second_kind_of_chart L (EllipticEHeadHasItsMeaning.real hE) fun a b c d e f t ha hc he ho _ hU hV hW hn => ?_
  change 0 < a at ha
  change 0 < c at hc
  change 0 < e at he
  change b/a < f/e at ho
  change (Real.sqrt (a+b*t^2)*Real.sqrt (c+d*t^2)*Real.sqrt (e+f*t^2)*(e+f*t^2)) ≠ 0 at hn
  have hU₀ : 0 < a+b*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))).symm)
  have hV₀ : 0 < c+d*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))).symm)
  have hW₀ : 0 < e+f*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul (left_ne_zero_of_mul hn)).symm)
  have norm {j l : ℝ} (hj : 0 < j) (hp : 0 < j+l*t^2) : 0 < 1+(l/j)*t^2 := by
    have hw : j*(1+(l/j)*t^2) = j+l*t^2 := by field_simp [hj.ne']
    rw [← hw] at hp
    exact pos_of_mul_pos_right hp hj.le
  have hC := norm he hW₀
  have hL₀ := sub_pos.mpr ho
  obtain ⟨hw₀, hw₁, hdom⟩ := OSR.RubiExtension.Toolkit.real_three_radical_domains ho (norm ha hU₀) (norm hc hV₀) hC
  have hderiv := OSR.RubiExtension.Toolkit.real_three_binomial_elliptic_e_positive_intercepts ha hc he ho hU₀ hV₀ hW₀
  refine ⟨(L.root_of_pos _ hL₀).1, (L.root_of_pos _ hC).1, (Real.sqrt_pos.mpr hC).ne',
    ⟨hw₀.le, hw₁.le⟩, Or.inr hdom,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hL₀).ne' (Real.sqrt_pos.mpr ha).ne')
      (Real.sqrt_pos.mpr hc).ne') (Real.sqrt_pos.mpr he).ne', hL₀.ne',
    hderiv.congr_deriv ?_⟩
  change _ = (c+d*t^2)/(Real.sqrt (a+b*t^2)*Real.sqrt (c+d*t^2)*Real.sqrt (e+f*t^2)*(e+f*t^2))
  nth_rw 2 [← Real.sq_sqrt hV₀.le]
  field_simp [(Real.sqrt_pos.mpr hV₀).ne']

private theorem exists_real_of_im_zero {z : ℂ} (h : z.im = 0) : ∃ r : ℝ, z = (r : ℂ) :=
  ⟨z.re, Complex.ext rfl (by simpa using h)⟩

private theorem exists_real_num_of_real_div {a b : ℂ} (ha : a ≠ 0)
    (hA : a.im = 0) (hB : (b/a).im = 0) : ∃ r : ℝ, b = (r : ℂ) := by
  obtain ⟨A, rfl⟩ := exists_real_of_im_zero hA
  obtain ⟨B, h⟩ := exists_real_of_im_zero hB
  refine ⟨B*A, ?_⟩
  rw [Complex.ofReal_mul, ← h, div_mul_cancel₀ _ ha]

theorem rubiExtension01_01_02ThreeBinomialSecondKind_holds_complex :
    rubiExtension01_01_02ThreeBinomialSecondKind.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialSecondKind.heads .complex := by
  refine .of_off_all_cuts (by decide) ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine second_kind_of_chart L (EllipticEHeadHasItsMeaning.complex hE) fun a b c d e f t ha hc he ho hb hU hV hW hn => ?_
  have hβi : (d/c).im = 0 := by
    rcases hb with h | h | h
    · exact h.2.1
    · exact h.1
    · simp [h]
  obtain ⟨b, rfl⟩ := exists_real_num_of_real_div (L.root_of_pos _ ha).2 ha.2.1 ho.1
  obtain ⟨d, rfl⟩ := exists_real_num_of_real_div (L.root_of_pos _ hc).2 hc.2.1 hβi
  obtain ⟨f, rfl⟩ := exists_real_num_of_real_div (L.root_of_pos _ he).2 he.2.1 ho.2.1
  obtain ⟨a, rfl⟩ := exists_real_of_im_zero ha.2.1
  obtain ⟨c, rfl⟩ := exists_real_of_im_zero hc.2.1
  obtain ⟨e, rfl⟩ := exists_real_of_im_zero he.2.1
  have ha₀ : 0 < a := ha.2.2
  have hc₀ : 0 < c := hc.2.2
  have he₀ : 0 < e := he.2.2
  have ho₀ : b/a < f/e := by simpa only [← Complex.ofReal_div, Complex.ofReal_re] using ho.2.2
  have hU₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hU (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have hV₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hV (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have hW₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hW (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have norm {j l : ℝ} (hj : 0 < j) (hp : (j : ℂ)+(l : ℂ)*t^2 ∈ Complex.slitPlane) :
      1+((l/j : ℝ) : ℂ)*t^2 ∈ Complex.slitPlane := by
    have hw : (j : ℂ)*(1+((l/j : ℝ) : ℂ)*t^2) = (j : ℂ)+(l : ℂ)*t^2 := by
      push_cast
      field_simp [show (j : ℂ) ≠ 0 by exact_mod_cast hj.ne']
    exact (OSR.RubiExtension.Toolkit.slit_positive_scale hj).mp (hw ▸ hp)
  have hC := norm he₀ hW₀
  have hgap : (f : ℂ)/(e : ℂ)-(b : ℂ)/(a : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr ho₀
  have hCr := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E) |>.2 hC
  have hGr := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E) |>.2 hgap
  push_cast at hCr
  obtain ⟨hw,hd⟩ := OSR.RubiExtension.Toolkit.complex_three_radical_domains ho₀ (norm ha₀ hU₀) (norm hc₀ hV₀) hC
  have hEd := hd.1
  push_cast at hw hEd
  have hderiv := OSR.RubiExtension.Toolkit.complex_three_binomial_elliptic_e_positive_intercepts ha₀ hc₀ he₀ ho₀ hU₀ hV₀ hW₀
  refine ⟨hGr.1, hCr.1, L.root_ne_zero hCr.1 hCr.2, hw, hEd, mul_ne_zero (mul_ne_zero (mul_ne_zero (L.root_ne_zero hGr.1 hGr.2)
    (L.root_ne_zero (L.root_of_pos _ ha).1 (L.root_of_pos _ ha).2))
    (L.root_ne_zero (L.root_of_pos _ hc).1 (L.root_of_pos _ hc).2))
    (L.root_ne_zero (L.root_of_pos _ he).1 (L.root_of_pos _ he).2), Complex.slitPlane_ne_zero hgap,
    hderiv.congr_deriv ?_⟩
  change _ = ((c : ℂ)+(d : ℂ)*t^2)/(ComplexFunctions.sqrt ((a : ℂ)+(b : ℂ)*t^2)*
    ComplexFunctions.sqrt ((c : ℂ)+(d : ℂ)*t^2)*ComplexFunctions.sqrt ((e : ℂ)+(f : ℂ)*t^2)*((e : ℂ)+(f : ℂ)*t^2))
  nth_rw 2 [← SymbolicDerivative.FnC.sqrt_sq ((c : ℂ)+(d : ℂ)*t^2)]
  field_simp [SymbolicDerivative.FnC.sqrt_ne_zero hV₀]

end OSR.RubiExtension.ThreeBinomialSecondKind
