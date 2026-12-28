module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # The complex elliptic E primitive of a square-root quartic over a square-root quadratic -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology
/-- The complex elliptic E has no excluded Legendre parameter. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain : CalculusRule := { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int 0) (.var "e")] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads


section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticEHeadHasItsMeaning I E DE)
    (hell : ∀ m, EllipticEDefinedWhereIntegrandDefined I DE m) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain.conditions rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain.body
      rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, hd, he⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  have e0 : e ≠ 0 := neg_ne_zero.mp (R.pos _ (R.neg_pos _ he)).2
  have hk : I.lt 0 (-(e * d⁻¹)) := by
    rw [← neg_mul]; exact S.mul _ _ (R.neg_pos _ he) (S.inv _ hd)
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 := (R.pos _ hk).2
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hq := R.sq _ (R.pos _ hk).1
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (I.root k 2 * v) ^ 2) := fun v => by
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
  let q := I.root k 2
  have q0 : q ≠ 0 := (SquareRootDefinedAndNonzero.of_pos R hk).ne R
  let m := b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))
  have eS (z : 𝕜) : 1 - m * I.sin z ^ 2 =
      a⁻¹ * (a + b * (I.sin (z / 2) / q) ^ 2 + c * (I.sin (z / 2) / q) ^ 4) := by
    have hz : 2 * (z / 2) = z := by field_simp
    nth_rw 1 [← hz]
    rw [T.sin_two, mul_pow, mul_pow, show I.cos (z / 2) ^ 2 =
      1 - I.sin (z / 2) ^ 2 by linear_combination C.sq (z / 2), hc, div_pow, div_pow]
    change _ = a⁻¹ * (a + b * (I.sin (z / 2) ^ 2 / q ^ 2) + -(b * k) * (I.sin (z / 2) ^ 4 / q ^ 4))
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, show q ^ 2 = k from hq]
    dsimp [m]
    field_simp
    ring
  have back (v : 𝕜) (hv : I.fnDefined .arcsin (q * v)) :
      I.sin ((2 * I.fn .arcsin (q * v)) / 2) / q = v := by
    rw [show 2 * I.fn .arcsin (q * v) / 2 = I.fn .arcsin (q * v) by field_simp,
      C.sin_arcsin _ hv, mul_comm q, mul_div_cancel_right₀ _ q0]
  have hdm : ∀ᶠ v in 𝓝 t, DE (2 * I.fn .arcsin (q * v)) m := by
    filter_upwards [h1.eventually_nhds, h7] with v hv hA
    refine hell _ _ ?_
    have hh : ContinuousAt (fun z => I.sin (z / 2) / q) (2 * I.fn .arcsin (q * v)) :=
      (((C.sin _).continuousAt.comp (by fun_prop : ContinuousAt (fun z : 𝕜 => z / 2) _)).div_const q)
    rw [ContinuousAt, back v hA.1] at hh
    refine (hh.eventually hv).mono fun z hz => ?_
    rw [eS]
    exact (scaled _ hz).1
  have eSt : 1 - m * I.sin (2 * I.fn .arcsin (q * t)) ^ 2 =
      a⁻¹ * (a + b * t ^ 2 + c * t ^ 4) := by rw [eS, back t h7.self_of_nhds.1]
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul q)).const_mul 2)
  have ka := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have kd := (SquareRootDefinedAndNonzero.of_pos R hd).ne R
  have kk := (SquareRootDefinedAndNonzero.of_pos R hk).ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dE := (C.derivE _ _ hdm.self_of_nhds).comp t dq
  rw [eSt] at dE
  refine ⟨⟨⟨(R.pos _ ha).1, ⟨(R.pos _ hd).1, .inl d0, (R.pos _ hk).1⟩, .inl ⟨kd, kk⟩⟩,
    ⟨⟨⟨.inl d0, (R.pos _ hk).1⟩, h7.mono fun v hv => hv.1⟩, .inl ⟨a0, e0⟩⟩,
    hdm⟩, (dE.const_mul _).congr_deriv ?_⟩
  rw [(scaled _ h1.self_of_nhds).2, h6.self_of_nhds.2]
  field_simp
  simp [q, mul_comm]


theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain.heads
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtComplexEllipticEDomain_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE) fun m => ellipticEDefinedWhereIntegrandDefined_complex m⟩


end slit

end OSR.Rubi
