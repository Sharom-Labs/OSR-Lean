module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules004To005
import OSR.Toolkit.SineEllipticMobius
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # The principal elliptic primitive on the sine Möbius chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Use the written principal radical chart rather than an ordering of the squared coefficients. -/
def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart : CalculusRule :=
  { rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormNondegenerate with
    id := "integration.rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:4"
    conditions := [.eq (.var "d") (.var "c"),
      .ne (.var "f") (.int 0),
      .or (.eq (.var "b") (.int 0)) (.gt (.pow (.var "b") (.int 2)) (.int 0)),
      .or (.eq (.var "b") (.int 0)) (.gt (.app2 .add (.var "a") (.var "b")) (.int 0)),
      .ne (.app2 .add (.var "a") (.var "b")) (.int 0)] }

noncomputable def rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart.heads : List HeadSemantics := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormNondegenerate.heads

theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart_holds_complex :
    rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let K := PowerDerivativeLaws.complexWithHeads E
  let R := EllipticRadicandLaws.complex E
  let T := BranchCutPointLaws.complex E
  let C := EllipticIntegralDerivativeLaws.complex E
  let rd := EllipticEHeadHasItsMeaning.complex hE
  simp [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨rfl, f0, hβ, hsum, ha0⟩ := hcs
  have hb : b = 0 ∨ (b.im = 0 ∧ (a+b).im = 0 ∧ 0 < (a+b).re) := by
    rcases hβ with h0 | ⟨_, hi, hr⟩
    · exact .inl h0
    rcases hsum with h0 | ⟨_, hsi, hsr⟩
    · exact .inl h0
    exact .inr ⟨im_eq_zero_of_positive_square hi hr, hsi, hsr⟩
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 : d ≠ 0 := by
    intro h
    have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (h3.self_of_nhds.imp_left fun h => mul_ne_zero h.1 h.2)
    simp [h] at hz
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (I.sin (e+f*v)) ∧
      SquareRootDefinedAndNonzero I (a+b*I.sin (e+f*v)) := by
    filter_upwards [h1.eventually_nhds,h2,h3] with v gu gs gz
    have hn := K.ne_zero_of_ne_zero_or_powDefined_neg_one (gz.imp_left fun h => mul_ne_zero h.1 h.2)
    refine ⟨.of_root_ne_zero R gs (left_ne_zero_of_mul hn), gu.self_of_nhds, fun hA => ?_⟩
    rcases hb with rfl | -
    · exact ha0 (by simpa using hA)
    by_cases hB : b = 0
    · exact ha0 (by simpa [hB] using hA)
    have du : HasStrictDerivAt (fun v => e+f*v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    have snd : HasStrictDerivAt I.sin (I.cos (e+f*v)) (e+f*v) := Complex.hasStrictDerivAt_sin _
    have hcos : I.cos (e+f*v) ≠ 0 := by
      intro hz
      have hq := C.sq (e+f*v)
      rw [hz] at hq
      have hp : (I.sin (e+f*v)-1)*(I.sin (e+f*v)+1) = 0 := by linear_combination hq
      rcases mul_eq_zero.1 hp with hs | hs
      · exact ha0 (by linear_combination hA-b*hs)
      · have hv := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1
          (show SquareRootDefinedAndNonzero I _ from .of_root_ne_zero R gs (left_ne_zero_of_mul hn))
        have eS : I.sin (e+f*v) = -1 := by linear_combination hs
        rw [eS, Complex.mem_slitPlane_iff] at hv
        norm_num at hv
    exact R.radicand_ne (f := fun v => a+b*I.sin (e+f*v))
      (((snd.comp v du).const_mul b).const_add a) (mul_ne_zero hB (mul_ne_zero hcos f0)) gu hA
  have g := h.mono fun v hv => sine_elliptic_mobius_chart E (b := b) (f := f) (e := e) (d := 1) (one_pow 2) hb
    (by simpa only [one_mul] using (show Complex.sin (e+f*v) ∈ Complex.slitPlane from squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 hv.1))
    (by simpa only [one_mul] using (show a+b*Complex.sin (e+f*v) ∈ Complex.slitPlane from squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 hv.2))
  simp only [one_mul,mul_one] at g
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_of_arcsin (g.mono fun _ hv => hv.2.2.1.1)
    (g.mono fun _ hv => hv.2.2.2.1.1) g.self_of_nhds.2.2.2.2
  obtain ⟨q0, q1, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  rw [q2, q3] at g3
  refine ⟨⟨⟨q0.1, .inl ⟨c0, f0⟩⟩, ⟨⟨g.mono fun _ hv => .inl hv.2.1.2, g1⟩,
    .inl q0.2⟩, g2⟩, ((g3.const_mul (-(I.root (a+b) 2 * (f⁻¹*d⁻¹)))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => by dsimp only; ring)⟩
  have k1 := q1.ne R
  have k2 := h.self_of_nhds.1.ne R
  have k3 := h.self_of_nhds.2.ne R
  have k4 := q1.2
  have k0 := q0.ne R
  have k6 := (SquareRootDefinedAndNonzero.of_pos R T.two_pos).ne R
  rw [show d + d * I.sin (e + f * t) = d * (1 + I.sin (e + f * t)) by ring]
  generalize 1 + I.sin (e + f * t) = z at *
  generalize I.root z 2 = Z at *
  generalize I.root (I.sin (e + f * t)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * t)) 2 = Y at *
  generalize I.root (a + b) 2 = W at *
  generalize I.root 2 2 = q at *
  field_simp

/-- The endpoint equality `a=b` is an actual complex source chart, not an excluded parameter. -/
theorem rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart_instance :
    let r := rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart
    let env : String → ℂ := fun k => if k = "e" then (Real.pi : ℂ)/6 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) r.body := by
  have hsin : Complex.sin ((Real.pi : ℂ)/6) = 1/2 := by
    norm_cast
    norm_num [Real.sin_pi_div_six]
  norm_num [rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormOnPrincipalSineMobiusChart, rubi04_01_02_03Rule004SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hsin, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt]

end OSR.Rubi
