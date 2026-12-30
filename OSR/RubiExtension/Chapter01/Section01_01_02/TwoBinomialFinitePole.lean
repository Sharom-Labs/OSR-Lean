module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.EllipticPi
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Toolkit.ThreeRadicalFinitePole
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.Elliptic
import OSR.Toolkit.SqrtRatioCut
import OSR.Toolkit.SlitRoots
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Finite pole with two positive-intercept quadratic radicals -/
namespace OSR.RubiExtension.TwoBinomialFinitePole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology OSR.RubiExtension.Toolkit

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
abbrev γ := mul (v "d") (inv (v "c"))
abbrev δ := mul (v "f") (inv (v "e"))
abbrev gap := sub γ α
abbrev difference := sub γ δ
abbrev parameter := mul γ (inv gap)
abbrev amplitude := Expr.app1 .arcsin (mul (mul (root gap) x) (inv (root (add (i 1) (mul γ (sq x))))))
abbrev scale := mul (mul (mul (root gap) (root (v "a"))) (root (v "c"))) (v "e")
abbrev body := inv (mul W (mul (root U) (root V)))
abbrev ellipticF (φ k : Expr) := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, k])
abbrev characteristic := mul difference (inv gap)
abbrev ellipticPi (n φ k : Expr) := Expr.head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, k])
abbrev result := mul (sub (mul γ (ellipticF amplitude parameter)) (mul δ (ellipticPi characteristic amplitude parameter)))
  (inv (mul scale difference))
abbrev conditions : List Condition := [.gt (v "a") (i 0), .gt (v "c") (i 0), .gt γ α,
  .ne γ δ, .or (.ge δ α) (.ge δ (i 0)), .or (.ge γ δ) (.ge (i 0) δ)]

/-- Positive intercepts and the ordering of the normalized slopes give an
arcsine amplitude signed by `x`. No local sign factor appears in the result. -/
def rubiExtension01_01_02TwoBinomialFinitePole : CalculusRule where
  id := "integration.rubiExtension01_01_02TwoBinomialFinitePole"
  shape := .antideriv
  x := "x"
  body := body
  result := result
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900023
  description := "Third-kind primitive for a finite pole in the common slope interval"
  provenance := ⟨.derived, []⟩

noncomputable def rubiExtension01_01_02TwoBinomialFinitePole.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

private theorem finite_pole_of_chart {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F : K → K → K} {Domain : K → K → Prop}
    (H : EllipticFHeadHasItsMeaning I F Domain) {Pi : K → K → K → K} {DPi : K → K → K → Prop}
    (piVal : ∀ n φ k, I.ext.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, k] = Pi n φ k)
    (piDom : ∀ n φ k, I.ext.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, k] ↔ DPi n φ k)
    (chart : ∀ (a b c d e f t : K),
      I.lt 0 a → I.lt 0 c → e ≠ 0 → I.lt (b/a) (d/c) → d/c ≠ f/e →
      ((I.lt (b/a) (f/e) ∨ f/e = b/a) ∨ (I.lt 0 (f/e) ∨ f/e = 0)) →
      ((I.lt (f/e) (d/c) ∨ d/c = f/e) ∨ (I.lt (f/e) 0 ∨ 0 = f/e)) →
      I.rootDefined (a+b*t^2) 2 → I.rootDefined (c+d*t^2) 2 →
      (e+f*t^2)*(I.root (a+b*t^2) 2 * I.root (c+d*t^2) 2) ≠ 0 →
      let s (u : K) := I.root u 2
      let g := d/c-b/a
      let k := (d/c)/g
      let n := (d/c-f/e)/g
      let w (z : K) := s g*z/s (1+(d/c)*z^2)
      I.rootDefined g 2 ∧ I.rootDefined (1+(d/c)*t^2) 2 ∧ s (1+(d/c)*t^2) ≠ 0 ∧
      I.fnDefined .arcsin (w t) ∧ Domain (I.fn .arcsin (w t)) k ∧ DPi n (I.fn .arcsin (w t)) k ∧
      s g*s a*s c*e*(d/c-f/e) ≠ 0 ∧ g ≠ 0 ∧
      HasDerivAt (fun z => ((d/c)*F (I.fn .arcsin (w z)) k - (f/e)*Pi n (I.fn .arcsin (w z)) k)/
          (s g*s a*s c*e*(d/c-f/e)))
        (((e+f*t^2)*(s (a+b*t^2)*s (c+d*t^2)))⁻¹) t) :
    AntiderivativeHoldsForAllExponents I P "x" conditions body result := by
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let s (u : K) := I.root u 2
  let g := d/c-b/a
  let k := (d/c)/g
  let n := (d/c-f/e)/g
  let w (z : K) := s g*z/s (1+(d/c)*z^2)
  obtain ⟨ha,hc,ho,hne,hlo,hhi,-⟩ := L.allConditionsHold_of_conditions hcs
  have ha' : I.lt 0 a := by simpa [exprValue] using ha.2.2
  have hc' : I.lt 0 c := by simpa [exprValue] using hc.2.2
  have he' : e ≠ 0 := by simpa [TermIsDefined,exprValue,Expr.closed,e] using hne.2.1
  have ho' : I.lt (b/a) (d/c) := by
    simpa [exprValue,L.pow.pow_neg_one,a,b,c,d,div_eq_mul_inv] using ho.2.2
  have hne' : d/c ≠ f/e := by
    simpa [exprValue,L.pow.pow_neg_one,c,d,e,f,div_eq_mul_inv] using hne.2.2
  have hlo' : (I.lt (b/a) (f/e) ∨ f/e = b/a) ∨ (I.lt 0 (f/e) ∨ f/e = 0) := by
    exact hlo.elim (fun h => Or.inl (by simpa [exprValue,L.pow.pow_neg_one,a,b,e,f,div_eq_mul_inv] using h.2.2))
      (fun h => Or.inr (by simpa [exprValue,L.pow.pow_neg_one,e,f,div_eq_mul_inv] using h.2.2))
  have hhi' : (I.lt (f/e) (d/c) ∨ d/c = f/e) ∨ (I.lt (f/e) 0 ∨ 0 = f/e) := by
    exact hhi.elim (fun h => Or.inl (by simpa [exprValue,L.pow.pow_neg_one,c,d,e,f,div_eq_mul_inv] using h.2.2))
      (fun h => Or.inr (by simpa [exprValue,L.pow.pow_neg_one,e,f,div_eq_mul_inv] using h.2.2))
  obtain ⟨haR,haN⟩ := L.root_of_pos a ha'
  obtain ⟨hcR,hcN⟩ := L.root_of_pos c hc'
  have heach := hF.mono fun z hz => by
    have hz := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz
    have hz' : I.rootDefined (a+b*z^2) 2 ∧ I.rootDefined (c+d*z^2) 2 := by
      simpa [TermIsDefined, exprValue, Function.update,L.pow.pow_two,a,b,c,d] using hz.1.2
    have hn : (e+f*z^2)*(s (a+b*z^2)*s (c+d*z^2)) ≠ 0 := by
      simpa [exprValue, Function.update,L.pow.pow_two,a,b,c,d,e,f,s] using hz.2 (by decide)
    exact chart a b c d e f z ha' hc' he' ho' hne' hlo' hhi' hz'.1 hz'.2 hn
  refine ⟨?_, ?_⟩
  · filter_upwards [heach] with z ⟨hg,hC,hCn,hw,hD,hPi,hs,hn,_⟩
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [a,b,c,d,e,f,s,w,k,n,g,div_eq_mul_inv] at hg hC hCn hw hD hPi hs hn haR haN hcR hcN
    simp [result, amplitude, scale, characteristic, parameter, gap, difference, TermIsDefined, exprValue, Function.update, L.pow.pow_two,
      L.pow.pow_neg_one, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      H.dom, piDom, hg,hC,hCn,hw,hD,hPi,hs,hn,haR,haN,hcR,hcN,he']
  · obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := heach.self_of_nhds
    convert hd using 1
    · funext z
      simp [result, characteristic, amplitude, parameter, scale, gap, evalWithPowers, evalArgumentsWithPowers, Function.update, L.pow.pow_two,
        L.pow.pow_neg_one, H.val, piVal, s, w, k, n, g, a,b,c,d,e,f,div_eq_mul_inv]
    · simp [body, evalWithPowers,Function.update,L.pow.pow_two,L.pow.pow_neg_one,s,a,b,c,d,e,f,div_eq_mul_inv]

theorem rubiExtension01_01_02TwoBinomialFinitePole_holds_real :
    rubiExtension01_01_02TwoBinomialFinitePole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02TwoBinomialFinitePole.heads .real := by
  refine ⟨by simp [rubiExtension01_01_02TwoBinomialFinitePole.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have hF : E.Admits HeadSemantics.real [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02TwoBinomialFinitePole.heads])
  have hPi : E.Admits HeadSemantics.real [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02TwoBinomialFinitePole.heads])
  let L := InterpretationLaws.realWithHeads E
  refine finite_pole_of_chart L (EllipticFHeadHasItsMeaning.real hF)
    (fun n φ k => (ReadsPi.real hPi n φ k).1) (fun n φ k => (ReadsPi.real hPi n φ k).2)
    fun a b c d e f t ha hc he ho hne _ _ _ _ hn => ?_
  change 0 < a at ha
  change 0 < c at hc
  change b/a < d/c at ho
  change (e+f*t^2)*(Real.sqrt (a+b*t^2)*Real.sqrt (c+d*t^2)) ≠ 0 at hn
  have hU : 0 < a+b*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (left_ne_zero_of_mul (right_ne_zero_of_mul hn)).symm)
  have hV : 0 < c+d*t^2 := (Real.sqrt_pos).mp
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul (right_ne_zero_of_mul hn)).symm)
  have hW := left_ne_zero_of_mul hn
  have norm {j l : ℝ} (hj : 0 < j) (hp : 0 < j+l*t^2) : 0 < 1+(l/j)*t^2 := by
    have hw : j*(1+(l/j)*t^2) = j+l*t^2 := by field_simp [hj.ne']
    rw [← hw] at hp
    exact pos_of_mul_pos_right hp hj.le
  have hC := norm hc hV
  have hD : 1+(f/e)*t^2 ≠ 0 := by
    intro hh
    apply hW
    calc
      e+f*t^2 = e*(1+(f/e)*t^2) := by field_simp [he]
      _ = 0 := by rw [hh,mul_zero]
  have hG := sub_pos.mpr ho
  obtain ⟨hw₀,hw₁,hd⟩ := real_three_radical_domains (β := 0) ho (norm ha hU) (by norm_num) hC
  have hπ := real_three_radical_finite_domain (β := 0) ho (norm ha hU) (by norm_num) hC hD
  simp only [sub_zero] at hd hπ
  exact ⟨(L.root_of_pos _ hG).1, (L.root_of_pos _ hC).1, (Real.sqrt_pos.mpr hC).ne',
    ⟨hw₀.le,hw₁.le⟩, hd, hπ,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hG).ne' (Real.sqrt_pos.mpr ha).ne')
      (Real.sqrt_pos.mpr hc).ne') he) (sub_ne_zero.mpr hne), hG.ne',
    real_two_binomial_finite_pole ha hc he ho hne hU hV hW⟩

private theorem exists_real_of_im_zero {z : ℂ} (h : z.im = 0) : ∃ r : ℝ, z = (r : ℂ) :=
  ⟨z.re, Complex.ext rfl (by simpa using h)⟩

private theorem exists_real_num_of_real_div {a b : ℂ} (ha : a ≠ 0)
    (hA : a.im = 0) (hB : (b/a).im = 0) : ∃ r : ℝ, b = (r : ℂ) := by
  obtain ⟨A, rfl⟩ := exists_real_of_im_zero hA
  obtain ⟨B, h⟩ := exists_real_of_im_zero hB
  refine ⟨B*A, ?_⟩
  rw [Complex.ofReal_mul, ← h, div_mul_cancel₀ _ ha]

theorem rubiExtension01_01_02TwoBinomialFinitePole_holds_complex :
    rubiExtension01_01_02TwoBinomialFinitePole.HoldsForAllExponentsWithHeads
      rubiExtension01_01_02TwoBinomialFinitePole.heads .complex := by
  refine .of_off_all_cuts (by decide) ⟨by simp [rubiExtension01_01_02TwoBinomialFinitePole.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have hF : E.Admits HeadSemantics.complex [Heads.ellipticF] := fun h hh => hE h (by simp_all [rubiExtension01_01_02TwoBinomialFinitePole.heads])
  have hPi : E.Admits HeadSemantics.complex [Heads.ellipticPi] := fun h hh => hE h (by simp_all [rubiExtension01_01_02TwoBinomialFinitePole.heads])
  let L := InterpretationLaws.complexWithHeads E
  refine finite_pole_of_chart L (EllipticFHeadHasItsMeaning.complex hF)
    (fun n φ k => (ReadsPi.complex hPi n φ k).1) (fun n φ k => (ReadsPi.complex hPi n φ k).2)
    fun a b c d e f t ha hc he ho hne hlo hhi hU hV hn => ?_
  obtain ⟨b,rfl⟩ := exists_real_num_of_real_div (L.root_of_pos _ ha).2 ha.2.1 ho.1
  obtain ⟨d,rfl⟩ := exists_real_num_of_real_div (L.root_of_pos _ hc).2 hc.2.1 ho.2.1
  obtain ⟨a,rfl⟩ := exists_real_of_im_zero ha.2.1
  obtain ⟨c,rfl⟩ := exists_real_of_im_zero hc.2.1
  have hδR : (f/e).im = 0 := by
    rcases hlo with (h | h) | (h | h)
    · exact h.2.1
    · simp only [h, ← Complex.ofReal_div, Complex.ofReal_im]
    · exact h.2.1
    · simp [h]
  obtain ⟨δ,hδ⟩ := exists_real_of_im_zero hδR
  have ha₀ : 0 < a := ha.2.2
  have hc₀ : 0 < c := hc.2.2
  have ho₀ : b/a < d/c := by simpa only [← Complex.ofReal_div, Complex.ofReal_re] using ho.2.2
  have le_cast {u w : ℝ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt u w ∨ (w : ℂ) = u) : u ≤ w := by
    rcases h with h | h
    · exact le_of_lt (by simpa only [Complex.ofReal_re] using h.2.2)
    · exact le_of_eq (Complex.ofReal_injective h.symm)
  have hlo₀ : b/a ≤ δ ∨ 0 ≤ δ := by
    rcases hlo with h | h
    · exact Or.inl (le_cast (by simpa only [hδ, ← Complex.ofReal_div] using h))
    · exact Or.inr (le_cast (by simpa only [hδ, Complex.ofReal_zero] using h))
  have hhi₀ : δ ≤ d/c ∨ δ ≤ 0 := by
    rcases hhi with h | h
    · exact Or.inl (le_cast (by simpa only [hδ, ← Complex.ofReal_div] using h))
    · exact Or.inr (le_cast (by simpa only [hδ, Complex.ofReal_zero] using h))
  have hne₀ : d/c ≠ δ := by
    intro h
    apply hne
    rw [hδ, ← Complex.ofReal_div, h]
  have hU₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hU (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have hV₀ := mem_slitPlane_of_rootDefined_of_root_ne_zero (E := E) hV (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have norm {j l : ℝ} (hj : 0 < j) (hp : (j : ℂ)+(l : ℂ)*t^2 ∈ Complex.slitPlane) :
      1+((l/j : ℝ) : ℂ)*t^2 ∈ Complex.slitPlane := by
    have hw : (j : ℂ)*(1+((l/j : ℝ) : ℂ)*t^2) = (j : ℂ)+(l : ℂ)*t^2 := by
      push_cast
      field_simp [show (j : ℂ) ≠ 0 by exact_mod_cast hj.ne']
    exact (slit_positive_scale hj).mp (hw ▸ hp)
  have hA := norm ha₀ hU₀
  have hC := norm hc₀ hV₀
  have hB : (1 : ℂ) + (↑(0 : ℝ) : ℂ)*t^2 ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  have hD : 1+(δ : ℂ)*t^2 ∈ Complex.slitPlane := by
    rcases hlo₀ with hlo₀ | hlo₀ <;> rcases hhi₀ with hhi₀ | hhi₀
    · exact complex_finite_pole_slit_of_between hlo₀ hhi₀ hA hC
    · exact complex_finite_pole_slit_of_between hlo₀ hhi₀ hA hB
    · exact complex_finite_pole_slit_of_between hlo₀ hhi₀ hB hC
    · exact complex_finite_pole_slit_of_between hlo₀ hhi₀ hB hB
  have hG : (d : ℂ)/(c : ℂ)-(b : ℂ)/(a : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr ho₀
  have hCr := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E) |>.2 hC
  have hGr := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E) |>.2 hG
  obtain ⟨hw,hd⟩ := complex_three_radical_domains ho₀ hA hB hC
  have hπ := complex_three_radical_finite_domain ho₀ hA hB hC hD
  push_cast at hCr hw hd hπ
  simp only [sub_zero] at hd hπ
  refine ⟨hGr.1, hCr.1, L.root_ne_zero hCr.1 hCr.2, hw, hd, ?_,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (L.root_ne_zero hGr.1 hGr.2)
    (L.root_ne_zero (L.root_of_pos _ ha).1 (L.root_of_pos _ ha).2))
    (L.root_ne_zero (L.root_of_pos _ hc).1 (L.root_of_pos _ hc).2)) he) (sub_ne_zero.mpr hne), Complex.slitPlane_ne_zero hG,
    complex_two_binomial_finite_pole ha₀ hc₀ he ho₀ hne₀ hδ hU₀ hV₀ hD⟩
  rw [hδ]
  exact hπ

end OSR.RubiExtension.TwoBinomialFinitePole
