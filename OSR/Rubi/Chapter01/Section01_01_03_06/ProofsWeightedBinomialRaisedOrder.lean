module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule017XPowerTimesTwoBinomialPowersTimesBinomialReduction
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weighted reductions raising the monomial order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Raising the weight uses the product law only at the increment `n`. -/
private theorem raise_weight (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    {g x m n : 𝕜} (h : (∃ j : ℤ, n = j) ∨ I.lt 0 g) (hm : P.powDefined (g * x) m)
    (hn : P.powDefined x n) :
    P.powDefined g n ∧ P.powDefined (g * x) (m + n) ∧
      P.pow (g * x) (m + n) = P.pow (g * x) m * (P.pow g n * P.pow x n) := by
  have hc := S.scale g x n h (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hm)).1 hn
  obtain ⟨hg, hs⟩ := L.alg.mul_base g x n h hc hn
  obtain ⟨hd, he⟩ := L.alg.add _ _ _ hm hc
  exact ⟨hg, hd, he.trans (congrArg (P.pow (g * x) m * ·) hs)⟩

def rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions : CalculusRule := { rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := "integration.rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:12"
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.conditions rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.body rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.result rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions, rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨hs, H2, hn1⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  obtain ⟨hp3, hp6⟩ := raise_weight L S hs H9 H10
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * P.pow g n * (m + 1) ≠ 0 := by
    rw [show a * P.pow g n * (m + 1) = P.pow g n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.alg.ne_zero _ _ hp3)) (H2)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, H10, H11⟩, H10, hp10.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10, hp7.1⟩, H10, H13⟩,
      hn2⟩, hp3, hn3⟩, ?_⟩
  have hx1 : P.pow g n ≠ 0 := (L.alg.ne_zero _ _ hp3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow g n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_real : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .real := rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_complex : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex


def rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions : CalculusRule := { rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate with
  id := "integration.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:15"
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.conditions
      rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.body
      rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.result rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions, rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hsplit, ha, hc, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := raise_weight L S (x := x) (m := m)
    (hsplit.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.2 hx.1).2.1
  obtain ⟨hgn, -, hup⟩ := hs t hX.self_of_nhds hN.self_of_nhds
  have hgn0 := L.alg.ne_zero _ _ hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (e * (a * c * g * (m + 1))⁻¹)).add (h1.const_mul ((a * c * P.pow g n * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hup, K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_real : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_complex : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InterpretationLaws.complex PositiveScaleLaws.complex

end OSR.Rubi
