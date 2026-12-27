module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule012XPowerTimesTwoBinomialPowersTimesBinomialReduction
public import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule016XPowerTimesTwoBinomialPowersTimesBinomialReduction
public import OSR.Toolkit.ReductionScale
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weighted reductions lowering the monomial order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Lowering the weight uses the quotient only after the increment has split. -/
private theorem lower_weight (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    {g x m n : 𝕜} (h : (∃ j : ℤ, n = j) ∨ I.lt 0 g) (hm : P.powDefined (g * x) m)
    (hn : P.powDefined x n) :
    P.powDefined g n ∧ P.powDefined (g * x) (m + -n) ∧
      P.pow (g * x) (m + -n) = P.pow (g * x) m * ((P.pow g n)⁻¹ * (P.pow x n)⁻¹) := by
  have hc := S.scale g x n h (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hm)).1 hn
  obtain ⟨hg, hs⟩ := L.alg.mul_base g x n h hc hn
  refine ⟨hg, L.pow_eq_of_two_exponent_integer_shift (v := g * x) (e := m + -n)
    1 (-1) 0 hm hc rfl (by push_cast; ring) ?_⟩
  rw [hs, zpow_one, zpow_neg, zpow_one, mul_inv_rev, zpow_zero, mul_one, mul_comm (P.pow x n)⁻¹]

def rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions : CalculusRule := { rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate with
  id := "integration.rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10"
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.conditions
      rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.body
      rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.result rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hsplit, hb, hn, hr, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := lower_weight L S (x := x) (m := m)
    (hsplit.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.2 hx.1).2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, -, hlow⟩ := hs t hX.self_of_nhds hN.self_of_nhds
  have hgn0 := L.alg.ne_zero _ _ hgn
  have hy0 := L.alg.ne_zero _ _ hN.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (P.pow g (n + -1) * (b * e + -(a * f)) * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_real : rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_complex : rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InterpretationLaws.complex PositiveScaleLaws.complex


def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions : CalculusRule := { rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate with
  id := "integration.rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14"
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.conditions
      rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.body
      rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.result rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hsplit, hb, hd, hs0⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := lower_weight L S (x := x) (m := m)
    (hsplit.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.2 hx.1).2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, -, hlow⟩ := hs t hX.self_of_nhds hN.self_of_nhds
  have hgn0 := L.alg.ne_zero _ _ hgn
  have hy0 := L.alg.ne_zero _ _ hN.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (f * P.pow g (n + -1) * (b * d * (m + n * (p + q + 1) + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * d * (m + n * (p + q + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize hs' : m + n * (p + q + 1) + 1 = s at hs0 ⊢
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs']
  ring

theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_real : rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_complex : rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InterpretationLaws.complex PositiveScaleLaws.complex

end OSR.Rubi
