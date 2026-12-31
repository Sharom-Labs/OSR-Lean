module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticPi
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Toolkit.ThreeRadicalInfinityPole
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.Elliptic
import OSR.Toolkit.SqrtRatioCut
import OSR.Toolkit.SlitRoots
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Pole above infinity for three positive-intercept quadratic radicals -/
namespace OSR.RubiExtension.ThreeBinomialInfinityPole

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
abbrev body := mul (sq x) (inv (mul (mul (root U) (root V)) (root W)))
abbrev ellipticF (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, k])
abbrev characteristic := mul γ (inv gap)
abbrev ellipticPi (n φ k : Expr) := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, k])
abbrev result := mul (sub (ellipticPi characteristic amplitude parameter) (ellipticF amplitude parameter))
  (inv (mul scale γ))
abbrev conditions : List Condition := [.gt (v "a") (i 0), .gt (v "c") (i 0), .gt (v "e") (i 0),
  .gt γ α, .or (.gt β (i 0)) (.ge (i 0) β), .ne (v "f") (i 0)]

/-- Positive intercepts and the ordering of the normalized slopes give an
arcsine amplitude signed by `x`. No local sign factor appears in the result. -/
def rubiExtension01_01_02ThreeBinomialInfinityPole : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialInfinityPole"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900022
  description := "Third-kind primitive for three quadratic radicals with positive intercepts"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02ThreeBinomialInfinityPole.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

private theorem infinity_pole_of_chart {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F : K → K → K} {Domain : K → K → Prop}
    (H : EllipticFHeadHasItsMeaning I F Domain) {Pi : K → K → K → K} {DPi : K → K → K → Prop}
    (piVal : ∀ n φ k, I.ext.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, k] = Pi n φ k)
    (piDom : ∀ n φ k, I.ext.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, k] ↔ DPi n φ k)
    (chart : ∀ (a b c d e f t : K),
      I.lt 0 a → I.lt 0 c → I.lt 0 e → f ≠ 0 → I.lt (b/a) (f/e) → (I.lt 0 (d/c) ∨ I.lt (d/c) 0 ∨ d/c = 0) →
      I.rootDefined (a+b*t^2) 2 → I.rootDefined (c+d*t^2) 2 → I.rootDefined (e+f*t^2) 2 →
      I.root (a+b*t^2) 2 * I.root (c+d*t^2) 2 * I.root (e+f*t^2) 2 ≠ 0 →
      let s (u : K) := I.root u 2
      let k := (f/e-d/c)/(f/e-b/a)
      let w (z : K) := s (f/e-b/a)*z/s (1+(f/e)*z^2)
      I.rootDefined (f/e-b/a) 2 ∧ I.rootDefined (1+(f/e)*t^2) 2 ∧ s (1+(f/e)*t^2) ≠ 0 ∧
      I.fnDefined .arcsin (w t) ∧ Domain (I.fn .arcsin (w t)) k ∧ DPi ((f/e)/(f/e-b/a)) (I.fn .arcsin (w t)) k ∧
      s (f/e-b/a)*s a*s c*s e*(f/e) ≠ 0 ∧ f/e-b/a ≠ 0 ∧
      HasDerivAt (fun z => (Pi ((f/e)/(f/e-b/a)) (I.fn .arcsin (w z)) k - F (I.fn .arcsin (w z)) k)/
          (s (f/e-b/a)*s a*s c*s e*(f/e)))
        (t^2/(s (a+b*t^2)*s (c+d*t^2)*s (e+f*t^2))) t) :
    AntiderivativeHoldsForAllExponents I P "x" conditions body result := by
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let s (u : K) := I.root u 2
  let k := (f/e-d/c)/(f/e-b/a)
  let w (z : K) := s (f/e-b/a)*z/s (1+(f/e)*z^2)
  have hc := L.allConditionsHold_of_conditions hcs
  obtain ⟨ha, hc', he, ho, hb, hf, -⟩ := hc
  have ha' : I.lt 0 a := by simpa [exprValue] using ha.2.2
  have hc₀ : I.lt 0 c := by simpa [exprValue] using hc'.2.2
  have he' : I.lt 0 e := by simpa [exprValue] using he.2.2
  have horder : I.lt (b/a) (f/e) := by
    simpa [exprValue, L.pow.pow_neg_one, a,b,e,f, div_eq_mul_inv] using ho.2.2
  have hβ : I.lt 0 (d/c) ∨ I.lt (d/c) 0 ∨ d/c = 0 := by
    rcases hb with h | h
    · exact Or.inl (by simpa [exprValue, L.pow.pow_neg_one, c,d, div_eq_mul_inv] using h.2.2)
    · exact Or.inr (by simpa [exprValue, L.pow.pow_neg_one, c,d, div_eq_mul_inv] using h.2.2)
  have hf₀ : f ≠ 0 := by simpa [exprValue] using hf.2.2
  obtain ⟨haR,haN⟩ := L.root_of_pos a ha'
  obtain ⟨hcR,hcN⟩ := L.root_of_pos c hc₀
  obtain ⟨heR,heN⟩ := L.root_of_pos e he'
  have heach := hF.mono fun z hz => by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    have hz' : (I.rootDefined (a+b*z^2) 2 ∧ I.rootDefined (c+d*z^2) 2) ∧ I.rootDefined (e+f*z^2) 2 := by
      simpa [TermIsDefined, exprValue, Function.update,L.pow.pow_two,a,b,c,d,e,f] using hz.2.1
    have hn : s (a+b*z^2) * s (c+d*z^2) * s (e+f*z^2) ≠ 0 := by
      simpa [exprValue, Function.update,L.pow.pow_two,a,b,c,d,e,f,s] using hz.2.2 (by decide)
    exact chart a b c d e f z ha' hc₀ he' hf₀ horder hβ hz'.1.1 hz'.1.2 hz'.2 hn
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hg,hC,hCn,hw,hD,hPi,hs,hn,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [a,b,c,d,e,f,s,w,k,div_eq_mul_inv] at hg hC hCn hw hD hPi hs hn haR haN hcR hcN heR heN
    simp [result, amplitude, scale, characteristic, parameter, gap, TermIsDefined, exprValue, Function.update, L.pow.pow_two,
      L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      H.dom, piDom, hg,hC,hCn,hw,hD,hPi,hs,hn,haR,haN,hcR,hcN,heR,heN]
  · obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    convert hd using 1
    · funext z
      simp [result, characteristic, amplitude, parameter, scale, gap, evalWithPowers, evalArgumentsWithPowers, Function.update, L.pow.pow_two,
        L.pow.pow_neg_one, H.val, piVal, s, w, k, a,b,c,d,e,f,div_eq_mul_inv]
    · simp [body, evalWithPowers,Function.update,L.pow.pow_two,L.pow.pow_neg_one,s,a,b,c,d,e,f,div_eq_mul_inv]

theorem rubiExtension01_01_02ThreeBinomialInfinityPole_holds_real :
    rubiExtension01_01_02ThreeBinomialInfinityPole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialInfinityPole.heads .real := by
  refine ⟨by simp [rubiExtension01_01_02ThreeBinomialInfinityPole.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have hF : E.Admits HeadSemantics.real [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialInfinityPole.heads])
  have hPi : E.Admits HeadSemantics.real [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialInfinityPole.heads])
  let L := InterpretationLaws.realWithHeads E
  refine infinity_pole_of_chart L (EllipticFHeadHasItsMeaning.real hF)
    (fun n φ k => (ReadsPi.real hPi n φ k).1) (fun n φ k => (ReadsPi.real hPi n φ k).2)
    fun a b c d e f t ha hc he hf ho _ hU hV hW hn => ?_
  change 0 < a at ha
  change 0 < c at hc
  change 0 < e at he
  change b/a < f/e at ho
  change (Real.sqrt (a+b*t^2)*Real.sqrt (c+d*t^2)*Real.sqrt (e+f*t^2)) ≠ 0 at hn
  have hU₀ : 0 < a+b*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (left_ne_zero_of_mul (left_ne_zero_of_mul hn)).symm)
  have hV₀ : 0 < c+d*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul (left_ne_zero_of_mul hn)).symm)
  have hW₀ : 0 < e+f*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul hn).symm)
  have norm {j l : ℝ} (hj : 0 < j) (hp : 0 < j+l*t^2) : 0 < 1+(l/j)*t^2 := by
    have hw : j*(1+(l/j)*t^2) = j+l*t^2 := by field_simp [hj.ne']
    rw [← hw] at hp
    exact pos_of_mul_pos_right hp hj.le
  have hC := norm he hW₀
  have hL₀ := sub_pos.mpr ho
  obtain ⟨hw₀, hw₁, hdom⟩ := OSR.RubiExtension.Toolkit.real_three_radical_domains ho (norm ha hU₀) (norm hc hV₀) hC
  exact ⟨(L.root_of_pos _ hL₀).1, (L.root_of_pos _ hC).1, (Real.sqrt_pos.mpr hC).ne',
    ⟨hw₀.le, hw₁.le⟩, hdom,
    OSR.RubiExtension.Toolkit.real_three_radical_infinity_domain ho (norm ha hU₀) (norm hc hV₀) hC,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hL₀).ne' (Real.sqrt_pos.mpr ha).ne')
      (Real.sqrt_pos.mpr hc).ne') (Real.sqrt_pos.mpr he).ne') (div_ne_zero hf he.ne'), hL₀.ne',
    OSR.RubiExtension.Toolkit.real_three_binomial_infinity_pole ha hc he ho hf hU₀ hV₀ hW₀⟩

private theorem exists_real_of_im_zero {z : ℂ} (h : z.im = 0) : ∃ r : ℝ, z = (r : ℂ) :=
  ⟨z.re, Complex.ext rfl (by simpa using h)⟩

private theorem exists_real_num_of_real_div {a b : ℂ} (ha : a ≠ 0)
    (hA : a.im = 0) (hB : (b/a).im = 0) : ∃ r : ℝ, b = (r : ℂ) := by
  obtain ⟨A, rfl⟩ := exists_real_of_im_zero hA
  obtain ⟨B, h⟩ := exists_real_of_im_zero hB
  refine ⟨B*A, ?_⟩
  rw [Complex.ofReal_mul, ← h, div_mul_cancel₀ _ ha]

theorem rubiExtension01_01_02ThreeBinomialInfinityPole_holds_complex :
    rubiExtension01_01_02ThreeBinomialInfinityPole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02ThreeBinomialInfinityPole.heads .complex := by
  refine .of_off_all_cuts (by decide) ⟨by simp [rubiExtension01_01_02ThreeBinomialInfinityPole.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have hF : E.Admits HeadSemantics.complex [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialInfinityPole.heads])
  have hPi : E.Admits HeadSemantics.complex [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02ThreeBinomialInfinityPole.heads])
  let L := InterpretationLaws.complexWithHeads E
  refine infinity_pole_of_chart L (EllipticFHeadHasItsMeaning.complex hF)
    (fun n φ k => (ReadsPi.complex hPi n φ k).1) (fun n φ k => (ReadsPi.complex hPi n φ k).2)
    fun a b c d e f t ha hc he hf ho hb hU hV hW hn => ?_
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
  have hU₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hU (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hV₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hV (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hW₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hW (right_ne_zero_of_mul hn)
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
  have hπ := OSR.RubiExtension.Toolkit.complex_three_radical_infinity_domain ho₀ (norm ha₀ hU₀) (norm hc₀ hV₀) hC
  push_cast at hw hd hπ
  exact ⟨hGr.1, hCr.1, L.root_ne_zero hCr.1 hCr.2, hw, hd, hπ, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (L.root_ne_zero hGr.1 hGr.2)
    (L.root_ne_zero (L.root_of_pos _ ha).1 (L.root_of_pos _ ha).2))
    (L.root_ne_zero (L.root_of_pos _ hc).1 (L.root_of_pos _ hc).2))
    (L.root_ne_zero (L.root_of_pos _ he).1 (L.root_of_pos _ he).2)) (div_ne_zero hf (L.root_of_pos _ he).2), Complex.slitPlane_ne_zero hgap,
    OSR.RubiExtension.Toolkit.complex_three_binomial_infinity_pole ha₀ hc₀ he₀ ho₀ (by exact_mod_cast hf) hU₀ hV₀ hW₀⟩

end OSR.RubiExtension.ThreeBinomialInfinityPole
