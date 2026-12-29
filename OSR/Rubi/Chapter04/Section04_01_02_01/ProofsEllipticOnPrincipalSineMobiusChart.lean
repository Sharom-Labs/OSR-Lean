module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SineEllipticMobius

@[expose] public section
noncomputable section

/-! # The principal elliptic primitive on the sine Möbius chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Use the written principal radical chart rather than an ordering of the squared coefficients. -/
def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart : CalculusRule :=
  { rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate with
    id := "integration.rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:80"
    conditions := [.eq (.pow (.var "d") (.int 2)) (.int 1),
      .ne (.var "f") (.int 0),
      .or (.eq (.app2 .mul (.var "b") (.var "d")) (.int 0)) (.gt (.pow (.app2 .mul (.var "b") (.var "d")) (.int 2)) (.int 0)),
      .or (.eq (.app2 .mul (.var "b") (.var "d")) (.int 0)) (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "d"))) (.int 0))] }

noncomputable def rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart.heads : List HeadSemantics := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate.heads

theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart_holds_complex :
    rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let K := PowerDerivativeLaws.complexWithHeads E
  let R := EllipticRadicandLaws.complex E
  let T := BranchCutPointLaws.complex E
  let C := EllipticIntegralDerivativeLaws.complex E
  let rd := EllipticFHeadHasItsMeaning.complex hE
  simp [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hds, f0, hβ, hsum⟩ := hcs
  have hd : d ^ 2 = 1 := by rcases hds with rfl | rfl <;> norm_num
  have eb : ∀ u, a + b * I.sin u = a + b * d * (d * I.sin u) := fun u => by
    linear_combination (-b * I.sin u) * hd
  dsimp only [I] at eb
  simp only [eb] at hF ⊢
  have hb : b*d = 0 ∨ ((b*d).im = 0 ∧ (a+b*d).im = 0 ∧ 0 < (a+b*d).re) := by
    rcases hβ with h0 | ⟨_, hi, hr⟩
    · exact .inl (mul_eq_zero.2 h0)
    rcases hsum with h0 | ⟨_, hsi, hsr⟩
    · exact .inl (mul_eq_zero.2 h0)
    exact .inr ⟨im_eq_zero_of_positive_square hi hr, hsi, hsr⟩
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (d * I.sin (e + f * v)) ∧
      SquareRootDefinedAndNonzero I (a + b * d * (d * I.sin (e + f * v))) := by
    filter_upwards [hF.1.1, hF.1.2, hF.2] with v g1 g2 g3
    have g3 : I.root (a + b * d * (d * I.sin (e + f * v))) 2 * I.root (d * I.sin
        (e + f * v)) 2 ≠ 0 :=
      K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g3)
    exact ⟨.of_root_ne_zero R g2 (right_ne_zero_of_mul g3), .of_root_ne_zero R g1 (left_ne_zero_of_mul g3)⟩
  have g := h.mono fun v hv => sine_elliptic_mobius_chart E (b := b*d) (f := f) (e := e) hd hb
    (show d*Complex.sin (e+f*v) ∈ Complex.slitPlane from squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 hv.1)
    (show a+b*d*(d*Complex.sin (e+f*v)) ∈ Complex.slitPlane from squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 hv.2)
  dsimp only at g
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (g.mono fun v hv => hv.2.2.1.1)
    (g.mono fun v hv => hv.2.2.2.1.1) g.self_of_nhds.2.2.2.2
  obtain ⟨q0, q1, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  rw [q2, q3] at g3
  have k0 := q0.ne R
  refine ⟨⟨⟨q0.1, .inl ⟨f0, k0⟩⟩, ⟨⟨g.mono fun _ hv => .inl hv.2.1.2, g1⟩,
    .inl q0.2⟩, g2⟩, ((g3.const_mul (-(2 * d * ((I.root (a + b*d) 2)⁻¹ * f⁻¹)))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => by dsimp only; ring)⟩
  have k1 := q1.ne R
  have k2 := h.self_of_nhds.1.ne R
  have k3 := h.self_of_nhds.2.ne R
  have k4 := q1.2
  have k5 := R.sq _ q1.1
  have k6 := (SquareRootDefinedAndNonzero.of_pos R T.two_pos).ne R
  have k7 := R.sq _ (R.pos _ T.two_pos).1
  generalize 1 + d * I.sin (e + f * t) = z at *
  generalize I.root z 2 = Z at *
  generalize I.root (d * I.sin (e + f * t)) 2 = X at *
  generalize I.root (a + b * d * (d * I.sin (e + f * t))) 2 = Y at *
  generalize I.root (a + b * d) 2 = W at *
  generalize I.root 2 2 = q at *
  subst k5
  field_simp
  linear_combination 2 * hd - k7

/-- The endpoint equality `a=b` is an actual complex source chart, not an excluded parameter. -/
theorem rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart_instance :
    let r := rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart
    let env : String → ℂ := fun k => if k = "e" then (Real.pi : ℂ)/6 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) r.body := by
  have hsin : Complex.sin ((Real.pi : ℂ)/6) = 1/2 := by
    norm_cast
    norm_num [Real.sin_pi_div_six]
  norm_num [rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormOnPrincipalSineMobiusChart, rubi04_01_02_01Rule083OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    intValue?_eq_some_iff, hsin, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt]

end OSR.Rubi
