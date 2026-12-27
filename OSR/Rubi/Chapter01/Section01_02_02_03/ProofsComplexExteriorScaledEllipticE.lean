module

import OSR.SymbolicDerivative.ComplexLaws
import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.EllipticScaledArcsine
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticExteriorScaledArcsine
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! Complex scaled arcsine forms for exterior quartic binomials. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

private theorem both_axes_cut_iff {z : ℂ} :
    z ∈ Complex.slitPlane ∧ -z ∈ Complex.slitPlane ↔ z.im ≠ 0 := by
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
  constructor
  · intro h hi
    linarith [h.1.resolve_right (not_not_intro hi), h.2.resolve_right (not_not_intro hi)]
  · exact fun h => ⟨Or.inr h, Or.inr h⟩

/-- Keep the printed ratio form off both axes, exactly where its roots and amplitude are valid. -/
def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => branchCutsAreThin_scaledArcsineAxisCuts (E := E))
    fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, complex_pow4] at hc hF ⊢
  simp [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, scaledArcsineAxisCuts, evalWithPowers, K.pow_two,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hC
  generalize env "a" = a, env "c" = b, env "d" = d, env "e" = e at *
  have ha : a.re < 0 := hc.1.2.2
  have hb : 0 < b.re := hc.2.1.2.2
  have haim : a.im = 0 := hc.1.1
  have hbim : b.im = 0 := hc.2.1.2.1
  have hae : a = (a.re : ℂ) := Complex.ext rfl (by simpa using haim)
  have hbe : b = (b.re : ℂ) := Complex.ext rfl (by simpa using hbim)
  generalize ha' : a.re = aR at *
  generalize hb' : b.re = bR at *
  subst a
  subst b
  have hDpos : 0 < -(aR * bR) := neg_pos.2 (mul_neg_of_neg_of_pos ha hb)
  have hD := Real.sqrt_pos.2 hDpos
  have hDsq := Real.sq_sqrt hDpos.le
  have rootD : (FieldInterpretation.complex.withHeadInterpretation E).root (-((aR : ℂ) * bR)) 2 =
      (√(-(aR * bR)) : ℝ) := by
    change ComplexFunctions.sqrt (-((aR : ℂ) * bR)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, complex_sqrt_ofReal hDpos.le]
  have rootDefD : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (-((aR : ℂ) * bR)) 2 := by
    refine ⟨intValue?_two_complex, Or.inl ?_⟩
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane]
    exact hDpos
  rw [rootD]
  generalize hd' : √(-(aR * bR)) = D at *
  let α := aR / (2 * D)
  let P := fun x : ℂ => (α : ℂ) + 2⁻¹ * x ^ 2
  let A := fun x : ℂ => (aR : ℂ) + bR * x ^ 4
  have dc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ac : (aR : ℂ) ≠ 0 := by exact_mod_cast ha.ne
  have αn : α < 0 := div_neg_of_neg_of_pos ha (by positivity)
  have α0 : (α : ℂ) ≠ 0 := by exact_mod_cast αn.ne
  have k0 : (4 : ℂ) * (D : ℂ) ^ 2 / aR ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 dc)) ac
  have fac (x : ℂ) : A x = (4 * (D : ℂ) ^ 2 / aR) * P x * (P x - x ^ 2) := by
    have hs : (D : ℂ) ^ 2 = -((aR : ℂ) * bR) := by exact_mod_cast hDsq
    dsimp only [A, P, α]
    push_cast
    field_simp [dc, ac]
    linear_combination 4 * x ^ 4 * hs
  have pform (x : ℂ) : (aR + (D : ℂ) * x ^ 2) * ((D : ℂ)⁻¹ * 2⁻¹) = P x := by
    dsimp only [P, α]
    push_cast
    field_simp [dc]
  have near := (hC.1.and hC.2).mono fun x h => both_axes_cut_iff.mp h
  have hdrel : (bR : ℂ) * d + e * D = 0 := by
    simpa only [rootD, hd'] using hc.2.2.2.2.2
  have bc : (bR : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have cuts (x : ℂ) (hx : (x ^ 2).im ≠ 0) : P x ∈ Complex.slitPlane ∧
      (P x - x ^ 2) / P x ∈ Complex.slitPlane ∧ (α : ℂ) / P x ∈ Complex.slitPlane := by
    have hp := (scaled_arcsine_exterior_cuts (b := 2⁻¹) αn (by norm_num) (x := x)).2 hx
    have hu := scaled_arcsine_exterior_arc (b := 2⁻¹) αn.ne (by norm_num) hx
    push_cast at hp hu
    exact ⟨hp.1, hu, hp.2⟩
  let U := fun x : ℂ => (P x - x ^ 2) / P x
  let V := fun x : ℂ => (α : ℂ) / P x
  have aux (x : ℂ) : (aR + (D : ℂ) * x ^ 2) = 2 * D * P x := by
    dsimp only [P, α]
    push_cast
    field_simp [dc]
  have up (x : ℂ) : (aR + -((D : ℂ) * x ^ 2)) * (aR + (D : ℂ) * x ^ 2)⁻¹ = U x := by
    rw [aux]; dsimp only [U]; rw [div_eq_mul_inv, mul_inv]
    have eq : (aR : ℂ) + -((D : ℂ) * x ^ 2) = 2 * D * (P x - x ^ 2) := by
      dsimp only [P, α]
      push_cast
      field_simp [dc]
      ring
    rw [eq]
    field_simp [dc]
  have vp (x : ℂ) : (aR : ℂ) * (aR + (D : ℂ) * x ^ 2)⁻¹ = V x := by
    rw [aux, mul_inv]; dsimp only [V]; rw [div_eq_mul_inv]
    push_cast [α]
    rw [div_eq_mul_inv]
    ring
  have dp (x : ℂ) : (aR + (D : ℂ) * x ^ 2) * (D : ℂ)⁻¹ = 2 * P x := by
    rw [aux]
    field_simp [dc]
  simp only [up, vp, dp, pform]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let T := PowerExtension.complexWithHeads E
  have h2pos : I.lt 0 2 := by
    change _ ∧ _ ∧ (0 : ℝ) < (2 : ℂ).re
    norm_num
  have h2D := R.pos _ h2pos
  have h2mul : ∀ᶠ x in 𝓝 t, I.rootDefined (2 * P x) 2 ∧
      I.root (2 * P x) 2 = I.root 2 2 * I.root (P x) 2 := by
    filter_upwards [near] with x hx
    have hIm : (P x).im ≠ 0 := by simpa [P, Complex.add_im, Complex.mul_im, Complex.inv_re, Complex.inv_im] using hx
    have hh : I.rootDefined (2 * P x) 2 :=
      ⟨intValue?_two_complex, Or.inl (Or.inr (by
        simpa [Complex.mul_im] using (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hIm)))⟩
    exact ⟨hh, (R.mul 2 (P x) h2pos hh).2⟩
  have bds x (hx : (x ^ 2).im ≠ 0) :=
    let h := cuts x hx
    hasDerivAt_elliptic_scaled_arcsine h.1 h.2.1 h.2.2
  have rd {z : ℂ} (hz : z ∈ Complex.slitPlane) : I.rootDefined z 2 := ⟨intValue?_two_complex, Or.inl hz⟩
  constructor
  · have hDpow : (D : ℂ) ≠ 0 ∨ T.powDefined (D : ℂ) (-1) := Or.inl dc
    have h2Dpow : (D : ℂ) ≠ 0 ∨ T.powDefined (2 * (D : ℂ)) (-1) := Or.inl dc
    have hraw : ∀ᶠ x in 𝓝 t, (aR : ℂ) + D * x ^ 2 ≠ 0 ∨ T.powDefined ((aR : ℂ) + D * x ^ 2) (-1) :=
      near.mono fun x hx => Or.inl (by
        rw [aux]
        exact mul_ne_zero (mul_ne_zero (by norm_num) dc) (Complex.slitPlane_ne_zero (cuts x hx).1))
    have hRoot2 := h2D.1
    have hRootA := hF.1
    have hRootP := near.mono fun x hx => rd (cuts x hx).1
    have hRootU := near.mono fun x hx => rd (cuts x hx).2.1
    have hRootV := near.mono fun x hx => rd (cuts x hx).2.2
    have hRoot2P := h2mul.mono fun _ h => h.1
    have hdenA : ∀ᶠ x in 𝓝 t, (bR : ℂ) ≠ 0 ∧ I.root (A x) 2 ≠ 0 ∨
        T.powDefined ((bR : ℂ) * I.root (A x) 2) (-1) := hA.mono fun _ hx =>
      Or.inl ⟨bc, sqrt_ne_zero_of_mem_slitPlane hx⟩
    have hdenV : ∀ᶠ x in 𝓝 t, ((bR : ℂ) ≠ 0 ∧ I.root (A x) 2 ≠ 0) ∧ I.root (V x) 2 ≠ 0 ∨
        T.powDefined ((bR : ℂ) * I.root (A x) 2 * I.root (V x) 2) (-1) := (hA.and near).mono fun x hx =>
      Or.inl ⟨⟨bc, sqrt_ne_zero_of_mem_slitPlane hx.1⟩, sqrt_ne_zero_of_mem_slitPlane (cuts x hx.2).2.2⟩
    have hdenP : ∀ᶠ x in 𝓝 t, I.root (P x) 2 ≠ 0 ∨ T.powDefined (I.root (P x) 2) (-1) :=
      near.mono fun x hx => Or.inl (sqrt_ne_zero_of_mem_slitPlane (cuts x hx).1)
    have hArg : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (x * (I.root (P x) 2)⁻¹) := near.mono fun x hx => by
      change (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin
        (x * (ComplexFunctions.sqrt (P x))⁻¹)
      simpa only [div_eq_mul_inv] using (bds x hx).1.self_of_nhds
    have hHead : ∀ᶠ x in 𝓝 t, ComplexEllipticEDomain (I.fn .arcsin (x * (I.root (P x) 2)⁻¹)) 2⁻¹ :=
      near.mono fun x hx => by
        change ComplexEllipticEDomain (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) 2⁻¹
        simpa only [div_eq_mul_inv, ComplexEllipticEDomain] using (bds x hx).2.1.self_of_nhds.1
    repeat' first | assumption | apply And.intro
  · obtain ⟨hp, hu, hv⟩ := cuts t near.self_of_nhds
    let k := (4 * (D : ℂ) ^ 2 / aR)
    have H := (hasDerivAt_weighted_exterior_scaled_arcsine α0 (by norm_num : (2 : ℂ)⁻¹ ≠ 0)
      (by norm_num) k0 hp hu hv (fac t ▸ hA.self_of_nhds)).const_mul e
    have cα : (α : ℂ) / (2 : ℂ)⁻¹ = -((D : ℂ) / bR) := by
      have hh : (D : ℂ) ^ 2 = -((aR : ℂ) * bR) := by exact_mod_cast hDsq
      dsimp only [α]
      push_cast
      field_simp [bc, dc]
      linear_combination hh
    refine (H.congr_deriv ?_).congr_of_eventuallyEq (h2mul.mono fun x hx => ?_)
    · change e * ((t ^ 2 + (α : ℂ) / (2 : ℂ)⁻¹) / ComplexFunctions.sqrt (k * P t * (P t - t ^ 2))) =
        (d + e * t ^ 2) * (ComplexFunctions.sqrt (A t))⁻¹
      rw [← fac t, cα]
      have dd : d = -(e * (D : ℂ) / bR) := by
        rw [← neg_div]; apply (eq_div_iff bc).2; linear_combination hdrel
      rw [dd]
      ring
    · change e * x * ((D : ℂ) + (bR : ℂ) * x ^ 2) * ((ComplexFunctions.sqrt (A x))⁻¹ * (bR : ℂ)⁻¹) +
        -(ComplexFunctions.sqrt 2 * e * (D : ℂ) * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (2 * P x) *
          ((ComplexFunctions.sqrt (V x))⁻¹ * ((ComplexFunctions.sqrt (A x))⁻¹ * (bR : ℂ)⁻¹)) *
          complexEllipticE (ComplexFunctions.arcsin (x * (ComplexFunctions.sqrt (P x))⁻¹)) 2⁻¹) = _
      change _ = e * (x * (P x - x ^ 2) / (((2 : ℂ)⁻¹ - 1) * ComplexFunctions.sqrt (k * P x * (P x - x ^ 2))) -
        ((α : ℂ) / ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ - 1))) * (ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
          (ComplexFunctions.sqrt (k * P x * (P x - x ^ 2)) * ComplexFunctions.sqrt (V x)) *
          complexEllipticE (ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))) 2⁻¹))
      have hx2 := hx.2
      change ComplexFunctions.sqrt (2 * P x) = ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (P x) at hx2
      rw [hx2, ← fac x]
      have hs := SymbolicDerivative.FnC.sqrt_sq (2 : ℂ)
      have hy : (P x - x ^ 2) / ((2 : ℂ)⁻¹ - 1) = x ^ 2 + (D : ℂ) / bR := by
        dsimp only [P]
        rw [show (D : ℂ) / bR = -((α : ℂ) / (2 : ℂ)⁻¹) by rw [cα, neg_neg]]; ring
      have hz : (α : ℂ) / ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ - 1)) = 2 * ((D : ℂ) / bR) := by
        rw [show (D : ℂ) / bR = -((α : ℂ) / (2 : ℂ)⁻¹) by rw [cα, neg_neg]]; ring
      rw [show x * (P x - x ^ 2) / (((2 : ℂ)⁻¹ - 1) * ComplexFunctions.sqrt (A x)) =
        x * ((P x - x ^ 2) / ((2 : ℂ)⁻¹ - 1)) / ComplexFunctions.sqrt (A x) by
          simp only [div_eq_mul_inv, mul_inv]; ring, hy, hz]
      simp only [div_eq_mul_inv, mul_inv]
      generalize ComplexFunctions.sqrt (2 : ℂ) = s at hs ⊢
      have hss := hs
      rw [pow_two] at hss
      rw [show s * e * (D : ℂ) * ComplexFunctions.sqrt (U x) * (s * ComplexFunctions.sqrt (P x)) =
        (s * s) * e * (D : ℂ) * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (P x) by ring, hss]
      field_simp [bc]; ring

/-- Express the same off-cut primitive using the quotient-root factors of rule 38. -/
def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    result := rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.result
    offCutComplex := scaledArcsineAxisCuts "x" }

def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => ⟨branchCutsAreThin_scaledArcsineAxisCuts, ?_⟩⟩
  intro env hc t hF
  have hsub : ∀ c ∈ rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro c hm
    apply hc c
    simp only [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [CalculusRule.awayFromBranchCuts, rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm]
  exact rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex.2 E hE |>.2 env hsub t hF

private def weightedExteriorSample (s : String) : ℂ := if s = "a" ∨ s = "d" then -1 else 1

private theorem weighted_exterior_sample_near {t : ℂ} (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, -1 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => -1 + x ^ 4) t by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds ht)

private theorem weighted_exterior_sample_body (E : HeadInterpretation ℂ) {t : ℂ}
    (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedExteriorSample "x" x) rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [weighted_exterior_sample_near ht] with x hx
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, DefinedWithPowers, evalWithPowers, K.pow_two, complex_pow4,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
    intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx]

private theorem weighted_exterior_sample_t_sq : ((2 : ℂ) * Complex.I) ^ 2 = -4 := by
  rw [mul_pow, Complex.I_sq]; norm_num

private theorem weighted_exterior_sample_t_four : ((2 : ℂ) * Complex.I) ^ 4 = 16 := by
  rw [show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, weighted_exterior_sample_t_sq]; norm_num

private theorem weighted_exterior_sample_good : (-1 + (2 + Complex.I) ^ 4 : ℂ) ∈ Complex.slitPlane := by
  exact Or.inr (by norm_num [pow_succ, Complex.mul_re, Complex.mul_im])

private theorem weighted_exterior_sample_defined {t : ℂ} (ht : -1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, Defined FieldInterpretation.complex (Function.update weightedExteriorSample "x" x) rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body := by
  filter_upwards [weighted_exterior_sample_near ht] with x hx
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, Defined, eval, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, hx, sqrt_ne_zero_of_mem_slitPlane hx,
    show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

/-- At `a = d = -1`, `c = e = 1`, and `x = 2i`, the amplitude root is cut but the integrand is not. -/
theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedExteriorSample c := by
    norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      complex_sqrt_one, show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -1 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.2 E hE weightedExteriorSample hc _ (weighted_exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, complex_sqrt_one,
    weighted_exterior_sample_t_sq, weighted_exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedExteriorSample c := by
    norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      complex_sqrt_one, show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -1 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE weightedExteriorSample (by constants_off_cuts [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample]) hc _ (weighted_exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, complex_sqrt_one,
    weighted_exterior_sample_t_sq, weighted_exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts env (2 + Complex.I) := by
  refine ⟨weightedExteriorSample, ?_, weighted_exterior_sample_defined weighted_exterior_sample_good⟩
  norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, intValue?_two_complex, complex_sqrt_one,
    show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

/-- At `a = d = -1`, `c = e = 1`, and `x = 2i`, the amplitude root is cut but the integrand is not. -/
theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedExteriorSample c := by
    norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      complex_sqrt_one, show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -1 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.2 E hE weightedExteriorSample hc _ (weighted_exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, complex_sqrt_one,
    weighted_exterior_sample_t_sq, weighted_exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) weightedExteriorSample c := by
    norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex,
      complex_sqrt_one, show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]
  have ht : -1 + ((2 : ℂ) * Complex.I) ^ 4 ∈ Complex.slitPlane := by
    rw [weighted_exterior_sample_t_four]; exact Or.inl (by norm_num)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE weightedExteriorSample (by constants_off_cuts [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample]) hc _ (weighted_exterior_sample_body E ht)).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, complex_sqrt_one,
    weighted_exterior_sample_t_sq, weighted_exterior_sample_t_four, Complex.mem_slitPlane_iff] at bad

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts env (2 + Complex.I) := by
  refine ⟨weightedExteriorSample, ?_, weighted_exterior_sample_defined weighted_exterior_sample_good⟩
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedExteriorSample, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, intValue?_two_complex, complex_sqrt_one,
    show intValue? (1 : ℂ) = some 1 from (intValue?_eq_some_iff _ _).mpr (by norm_num)]

end OSR.Rubi
