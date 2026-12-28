module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Weighted quartic elliptic primitives with a principal stationary square root

The square root of the constant scale cancels between the amplitude derivative and the prefactor.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

private def scale : Expr := .app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))

/-- The printed elliptic F formula with the principal value of the constant scale. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter : CalculusRule := { rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter.heads : List HeadSemantics := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate.heads


section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

private def chartF := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter.withRootAsParameter scale "Q"

private theorem chartF_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (hf : ∀ m, m ≠ 1 → EllipticFDefinedWhereIntegrandDefined I DF m) :
    AntiderivativeHoldsForAllExponents I P "x" chartF.conditions chartF.body
      chartF.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [chartF, scale, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions,
      Condition.replaceConstant, Expr.replaceConstant, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "Q" = Q at *
  obtain ⟨⟨-, hQ⟩, hab, ha, hd, e0, hbd⟩ := hcs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 : k ≠ 0 := by rw [← hk']; exact neg_ne_zero.mpr (mul_ne_zero e0 (inv_ne_zero d0))
  have q0 : Q ≠ 0 := by intro hz; exact k0 (by simpa [hz] using hQ.symm)
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hm : b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) ≠ 1 := fun hm => hbd (by
    field_simp at hm; linear_combination -d * hm)
  have hq : Q ^ 2 = k := by simpa only [pow_two] using hQ
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (Q * v) ^ 2) := fun v => by
    rw [mul_pow, hq]; ring
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (a + b * v ^ 2 + c * v ^ 4) ∧ SquareRootDefinedAndNonzero I (d + -(k * d) * v ^ 2) := by
    filter_upwards [h1, h2, h3] with v g1 g2 g3
    have g3 : I.root (d + -(k * d) * v ^ 2) 2 * I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 :=
      K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g3)
    exact ⟨.of_root_ne_zero R g2 (right_ne_zero_of_mul g3), .of_root_ne_zero R g1 (left_ne_zero_of_mul g3)⟩
  have eS : ∀ v, SquareRootDefinedAndNonzero I (d + -(k * d) * v ^ 2) →
      1 - b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) * I.sin (2 * I.fn .arcsin (Q * v)) ^ 2 =
        a⁻¹ * (a + b * v ^ 2 + c * v ^ 4) := fun v hv => by
    obtain ⟨g1, -⟩ := C.arcsin _ (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv).1.1 (SquareRootDefinedAndNonzero.of_pos_mul R hd
        (eD v) hv).1.2
    have hs := C.sin_arcsin _ g1
    have hc2 := C.sq (I.fn .arcsin (Q * v))
    rw [hs, mul_pow, hq] at hc2
    have : I.cos (I.fn .arcsin (Q * v)) ^ 2 = 1 - k * v ^ 2 := by linear_combination hc2
    rw [T.sin_two, hs, mul_pow, mul_pow, mul_pow, this, hq, hc]
    field_simp; ring
  have h5 := h.mono fun v hv => SquareRootDefinedAndNonzero.mul R S (S.inv _ ha) hv.1
  have h6 := h.mono fun v hv => (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2)
  have h7 := h.mono fun v hv => C.arcsin _ (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2).1.1
    (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2).1.2
  have hdm : ∀ᶠ v in 𝓝 t, DF (2 * I.fn .arcsin (Q * v))
      (b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))) := (h.and h5).mono fun v hv =>
    hf _ hm _ (by rw [eS v hv.1.2]; exact hv.2.1.1) (by rw [eS v hv.1.2]; exact hv.2.1.2)
  obtain ⟨oA, oD⟩ := h.self_of_nhds
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul (Q))).const_mul 2)
  have ia := (T.inv _ (SquareRootDefinedAndNonzero.of_pos R ha)).2
  have ka := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have kd := (SquareRootDefinedAndNonzero.of_pos R hd).ne R
  have nA := oA.ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dF := (C.derivF _ _ hdm.self_of_nhds).comp t dq
  rw [eS t oD] at dF
  refine ⟨⟨⟨⟨(R.pos _ ha).1, (R.pos _ hd).1⟩, .inl ⟨⟨ka, kd⟩, q0⟩⟩,
    ⟨h7.mono fun v hv => hv.1, .inl ⟨a0, e0⟩⟩, hdm⟩,
    (dF.const_mul _).congr_deriv ?_⟩
  rw [h5.self_of_nhds.2, ia, h6.self_of_nhds.2]
  field_simp


end

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter.heads
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter scale "Q" (by decide) ?_ ?_
  · intro E env hc
    simp [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hc
    have hd : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (env "d") := by tauto
    have d0 := (EllipticRadicandLaws.complex E).pos _ hd |>.2
    simp [scale, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers, d0]
  · exact ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => chartF_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) fun _ h => ellipticFDefinedWhereIntegrandDefined_complex h⟩

/-- The printed elliptic E formula with the principal value of the constant scale. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale : CalculusRule := { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm with
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.heads


section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

private def chartE := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale.withRootAsParameter scale "Q"

private theorem chartE_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (_S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticEHeadHasItsMeaning I E DE)
    (hell : ∀ m, EllipticEDefinedWhereIntegrandDefined I DE m) :
    AntiderivativeHoldsForAllExponents I P "x" chartE.conditions chartE.body
      chartE.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [chartE, scale, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions,
      Condition.replaceConstant, Expr.replaceConstant, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "Q" = Q at *
  obtain ⟨⟨-, hQ⟩, hab, ha, hd, e0⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 : k ≠ 0 := by rw [← hk']; exact neg_ne_zero.mpr (mul_ne_zero e0 (inv_ne_zero d0))
  have q0 : Q ≠ 0 := by intro hz; exact k0 (by simpa [hz] using hQ.symm)
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hq : Q ^ 2 = k := by simpa only [pow_two] using hQ
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (Q * v) ^ 2) := fun v => by
    rw [mul_pow, hq]; ring
  have hD : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (d + -(k * d) * v ^ 2) := by
    filter_upwards [h2, h3] with v hv h0
    exact .of_root_ne_zero R hv (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using h0))
  have h6 := hD.mono fun v hv => SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv
  have h7 := h6.mono fun v hv => C.arcsin _ hv.1.1 hv.1.2
  have scaled (u : 𝕜) (hu : I.rootDefined u 2) :
      I.rootDefined (a⁻¹ * u) 2 ∧ I.root u 2 = I.root a 2 * I.root (a⁻¹ * u) 2 := by
    have h : a * (a⁻¹ * u) = u := by rw [← mul_assoc, mul_inv_cancel₀ a0, one_mul]
    obtain ⟨h1, h2⟩ := R.mul a (a⁻¹ * u) ha (h.symm ▸ hu)
    exact ⟨h1, by simpa only [h] using h2⟩
  let m := b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))
  have eS (z : 𝕜) : 1 - m * I.sin z ^ 2 =
      a⁻¹ * (a + b * (I.sin (z / 2) / Q) ^ 2 + c * (I.sin (z / 2) / Q) ^ 4) := by
    have hz : 2 * (z / 2) = z := by field_simp
    nth_rw 1 [← hz]
    rw [T.sin_two, mul_pow, mul_pow, show I.cos (z / 2) ^ 2 =
      1 - I.sin (z / 2) ^ 2 by linear_combination C.sq (z / 2), hc, div_pow, div_pow]
    change _ = a⁻¹ * (a + b * (I.sin (z / 2) ^ 2 / Q ^ 2) + -(b * k) * (I.sin (z / 2) ^ 4 / Q ^ 4))
    rw [show Q ^ 4 = (Q ^ 2) ^ 2 by ring, show Q ^ 2 = k from hq]
    dsimp [m]
    field_simp
    ring
  have back (v : 𝕜) (hv : I.fnDefined .arcsin (Q * v)) :
      I.sin ((2 * I.fn .arcsin (Q * v)) / 2) / Q = v := by
    rw [show 2 * I.fn .arcsin (Q * v) / 2 = I.fn .arcsin (Q * v) by field_simp,
      C.sin_arcsin _ hv, mul_comm Q, mul_div_cancel_right₀ _ q0]
  have hdm : ∀ᶠ v in 𝓝 t, DE (2 * I.fn .arcsin (Q * v)) m := by
    filter_upwards [h1.eventually_nhds, h7] with v hv hA
    refine hell _ _ ?_
    have hh : ContinuousAt (fun z => I.sin (z / 2) / Q) (2 * I.fn .arcsin (Q * v)) :=
      (((C.sin _).continuousAt.comp (by fun_prop : ContinuousAt (fun z : 𝕜 => z / 2) _)).div_const Q)
    rw [ContinuousAt, back v hA.1] at hh
    refine (hh.eventually hv).mono fun z hz => ?_
    rw [eS]
    exact (scaled _ hz).1
  have eSt : 1 - m * I.sin (2 * I.fn .arcsin (Q * t)) ^ 2 =
      a⁻¹ * (a + b * t ^ 2 + c * t ^ 4) := by rw [eS, back t h7.self_of_nhds.1]
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul Q)).const_mul 2)
  have ka := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have kd := (SquareRootDefinedAndNonzero.of_pos R hd).ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dE := (C.derivE _ _ hdm.self_of_nhds).comp t dq
  rw [eSt] at dE
  refine ⟨⟨⟨(R.pos _ ha).1, (R.pos _ hd).1, .inl ⟨kd, q0⟩⟩,
    ⟨h7.mono fun v hv => hv.1, .inl ⟨a0, e0⟩⟩,
    hdm⟩, (dE.const_mul _).congr_deriv ?_⟩
  rw [(scaled _ h1.self_of_nhds).2, h6.self_of_nhds.2]
  field_simp



end

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale.heads
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter scale "Q" (by decide) ?_ ?_
  · intro E env hc
    simp [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hc
    have hd : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (env "d") := by tauto
    have d0 := (EllipticRadicandLaws.complex E).pos _ hd |>.2
    simp [scale, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers, d0]
  · exact ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => chartE_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE) fun m => ellipticEDefinedWhereIntegrandDefined_complex m⟩

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "c" then 0 else 1
    (∀ c ∈ rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter.body := by
  norm_num [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormWithPrincipalScaleAndNonunitParameter, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, PowerDerivativeLaws.complex.pow_two,
    FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "c" then 0 else 1
    (∀ c ∈ rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale.body := by
  norm_num [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormWithPrincipalScale, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, PowerDerivativeLaws.complex.pow_two,
    FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

end OSR.Rubi
