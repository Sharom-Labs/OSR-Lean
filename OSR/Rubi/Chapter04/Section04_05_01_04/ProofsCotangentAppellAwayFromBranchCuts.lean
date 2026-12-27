module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRule011
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.CotangentAppell
import OSR.Toolkit.EllipticPiComplex

import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot

import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def cotAppellCut (first : Bool) : Expr :=
  let u := Expr.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
  let a := Expr.var "a"
  let bc := Expr.app2 .mul (.var "b") (.app1 .csc u)
  .app2 .div (if first then a else bc) (.app2 .add a bc)

/-- The first Appell parameter must avoid the poles of `F₁(α; β₁, β₂; α + 1; z, w)`. -/
def cotAppellParameterCondition : Condition :=
  let α := Expr.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))
  .or (.nint α) (.gt α (.int 0))

/-- The printed Appell F₁ formula, excluding its parameter poles and the two varying cuts.
At `a = b = d = e = 1`, `c = π/6`, `m = n = 1/2`, `x = 0`, the cut radicands are `1/3` and `2/3`. -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm with
    id := "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts"
    conditions := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.conditions ++
      [cotAppellParameterCondition]
    offCutComplex := [cotAppellCut true, cotAppellCut false] }

noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.heads

private theorem cot_appell_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm, cotAppellParameterCondition, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, K.pow_two, K.pow_neg_one,
    intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "a" = a, hb : env "b" = b, hd : env "d" = d, he : env "e" = e, hc' : env "c" = c at *
  obtain ⟨_, _, _, hd0, _, ha0, hb0, _⟩ := hc
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (c+d*v) ≠ 0 := hF.2.1
  have hx : ∀ᶠ v in 𝓝 t, a + b * ComplexFunctions.csc (c+d*v) ≠ 0 := hF.2.2.mono fun v hv => K.ne_zero _ _ hv
  have hk := cosecant_hasNonzeroDerivativeNear hd0 hs
  simp only [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨(hs.and hx).mono fun v ⟨hv,hv'⟩ => ?_, (hk.ratio (α := a) (β := 0)
        (by simpa using neg_ne_zero.mpr (mul_ne_zero ha0 hb0)) hx).congr fun v => ?_⟩
    · simp [cotAppellCut,DefinedWithPowers,evalWithPowers,FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex,ha,hb,hc',hd,hv,hv']
    · simp [cotAppellCut,evalWithPowers,FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex,ha,hb,hc',hd,div_eq_mul_inv]
  · refine ⟨(hs.and hx).mono fun v ⟨hv,hv'⟩ => ?_, (hk.ratio (α := 0) (β := b)
        (by simpa using mul_ne_zero hb0 ha0) hx).congr fun v => ?_⟩
    · simp [cotAppellCut,DefinedWithPowers,evalWithPowers,FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex,ha,hb,hc',hd,hv,hv']
    · simp [cotAppellCut,evalWithPowers,FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex,ha,hb,hc',hd,div_eq_mul_inv]

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative (r := R) rfl rfl
    (by simp [R,rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts]) appellF1_allHeadsHaveMeaning_complex (fun E _ => cot_appell_cuts_thin E)
    fun E hE env hcs t hF hCuts => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have C := TrigAndExpLaws.complexWithHeads E
  have H := AppellF1DerivativeLaws.complex (by simp [R,rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts.heads,rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.heads]) hE
  have h2 : I.lt 0 2 := by norm_num [I,FieldInterpretation.complex,FieldInterpretation.withHeadInterpretation]
  simp [R, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAwayFromBranchCuts, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm, cotAppellParameterCondition, cotAppellCut, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, FieldInterpretation.toInt?_eq, intValue?_eq_some_iff,
    K.pow_neg_one, K.pow_two, div_eq_mul_inv] at hcs hF hCuts ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hab, hn, e0, d0, -, a0, b0, hB'⟩ := hcs
  have doubleOff {z : ℂ} (hz : z ∈ Complex.slitPlane) : 2*z ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_iff.mp hz with h|h
    · exact Complex.mem_slitPlane_iff.mpr (.inl (by simpa [Complex.mul_re] using mul_pos (by norm_num : (0:ℝ)<2) h))
    · exact Complex.mem_slitPlane_iff.mpr (.inr (by simpa [Complex.mul_im] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h))
  have hB : ¬IsNonpositiveInteger ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  simp only [C.csc_eq, C.cot_eq] at hF hCuts ⊢
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  have hR : ∀ᶠ v in 𝓝 t,
      (∀ q, P.powDefined 2 q ∧ P.powDefined (a * (a + b * (I.sin (c+d*v))⁻¹)⁻¹) q ∧
        P.powDefined (2 * (a * (a + b * (I.sin (c+d*v))⁻¹)⁻¹)) q) ∧
      1 - (b * (I.sin (c+d*v))⁻¹ + -a) * (a + b * (I.sin (c+d*v))⁻¹)⁻¹ ∈ Complex.slitPlane ∧
      1 - (a + -(b * (I.sin (c+d*v))⁻¹)) * (a + b * (I.sin (c+d*v))⁻¹)⁻¹ ∈ Complex.slitPlane := by
    filter_upwards [hCuts.1,hCuts.2,hF4] with v hv hu hD
    let s := (I.sin (c+d*v))⁻¹
    let X := a+b*s
    change a*X⁻¹ ∈ Complex.slitPlane at hv
    change b*s*X⁻¹ ∈ Complex.slitPlane at hu
    have hX : X ≠ 0 := K.ne_zero _ _ hD
    have ha2 := doubleOff hv
    have hb2 := doubleOff hu
    have e₁ : 1 - (b*s + -a)*X⁻¹ = 2*(a*X⁻¹) := by field_simp; dsimp only [X]; ring
    have e₂ : 1 - (a + -(b*s))*X⁻¹ = 2*(b*s*X⁻¹) := by field_simp; dsimp only [X]; ring
    exact ⟨fun q => ⟨.inl (by norm_num [Complex.mem_slitPlane_iff]),.inl hv,.inl ha2⟩, e₁ ▸ ha2, e₂ ▸ hb2⟩
  have s0 := C.csc_ne _ hF3.self_of_nhds
  have p1 := hF2.self_of_nhds
  have p2 := hF4.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hR.self_of_nhds
  refine ⟨⟨⟨⟨⟨⟨(r1 _).1, hF1, hF2.mono fun v hv => K.defined_add_one hv⟩, hF3, hF4⟩,
    .inl ⟨⟨d0, e0⟩, hm⟩⟩, ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    hR.mono (fun v hv => (hv.1 _).2.1)⟩,
    ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    hR.mono (fun v hv => ⟨by ring, hB, .inl hv.2.1, .inl hv.2.2⟩)⟩,
    ?_⟩
  exact hasDerivAt_cotangent_appell K A H C h2 hab a0 b0 e0 d0 hB s0 p1 p2 r1 r2 r3

end OSR.Rubi
