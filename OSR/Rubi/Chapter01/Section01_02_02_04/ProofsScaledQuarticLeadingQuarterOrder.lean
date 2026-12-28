module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quarter orders in the weighted quartic leading-term recurrence -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written monomial requires integral `4*p`, not integral `p`.
The stationary scale `c^p` is checked on its own power domain. -/
def rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder : CalculusRule := { rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:21"
  conditions := [.int (.app2 .mul (.int 4) (.var "p")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.pow (.var "c") (.var "p"))] }

/-- The heads `rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.heads : List OSR.HeadSemantics := []

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.conditions rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.body rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.result rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder, rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, hk1⟩, H2, H6, H9⟩ := hc
  have Hc : P.powDefined c p := by
    simpa only [Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] using H9
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have H3 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have hz1 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination f * h)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (k1 - 1) = f ^ k1 * f⁻¹ * (x ^ k1 * x⁻¹) := by
    rw [mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * p + -1 * 1) (r := P.pow (f * x) m
      * (f ^ k1 * f⁻¹ * (x ^ k1 * x⁻¹))) 1 (k1 - 1) H10 rfl
      (by push_cast; rw [← hk1]; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * p + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H3)
      (by push_cast; rw [← hk1]; ring) (hz1)
  have hz3 : f ^ (k1 - 2) = f ^ k1
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (f * x) ^ (k1 - 2) = f ^ k1 * (f ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹) := by
    rw [mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * p + -1 * 1 + -1) (r := P.pow (f * x) m
      * (f ^ k1 * (f ^ 2)⁻¹ * (x ^ k1 * (x ^ 2)⁻¹))) 1 (k1 - 2) H10 rfl
      (by push_cast; rw [← hk1]; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * p) (r := x ^ k1) (k1) (hn1)
      (by push_cast; exact hk1) rfl
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * p + -1 * 2) (r := x ^ k1 * (x ^ 2)⁻¹) (k1 - 2) (hn1)
      (by push_cast; rw [← hk1]; ring) (hz4)
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H12, Hc, hp8.1⟩, Hc, hp9.1⟩, ⟨⟨⟨⟨Hc, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero (zpow_ne_zero k1 H3)
          (inv_ne_zero (H3)))) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X3 at *
  generalize P.pow c p = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * p + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  rw [hk1]
  ring

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.heads
    rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder .real :=
  ⟨by simp [rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

private abbrev quarterOrder : Expr := .app2 .mul (.int 4) (.var "p")

-- The zero term is used only to tell the branch-transfer checker that the
-- shifted powers of `f*x` are covered; it is not part of the printed rule.
private def transferRule : CalculusRule := { rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder with
  body := .app2 .add rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.body
    (.app2 .mul (.int 0) (.pow (.app2 .mul (.var "f") (.var "x")) quarterOrder)) }

private theorem transferRule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] transferRule .complex :=
  holdsForAllExponentsWithHeads_of_turned_of_integers [quarterOrder] (by decide)
    (fun E env hc _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact exists_integer_of_int (hc _ (.head _)))
    (by simp [AllHeadsHaveMeaning]) (fun h => absurd rfl h) (.inl rfl)
    (fun E _ δ h0 h1 => by
      rw [holdsForIntegrandWithPowers_iff]
      have h0' : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.HoldsForIntegrandWithPowers _
          (PowerExtension.turned E δ) rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.body :=
        rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)
      have h := holdsForIntegrandWithPowers_iff.1 h0'
      change rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.HoldsOnDomain _ _ _ _ transferRule.body
      intro env hc t hF
      have h' := h env hc t (hF.mono fun _ hv => hv.1)
      simpa only [transferRule, evalWithPowers, Int.cast_zero, zero_mul, add_zero] using h')

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.heads
    rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder .complex := by
  refine ⟨transferRule_holds_complex.1, fun E hE => ⟨fun h => absurd rfl h, ?_, ?_⟩⟩
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)
  have h := (transferRule_holds_complex.2 E hE).2.2
  change rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.HoldsOnDomain _ _ _ _ transferRule.body at h
  change rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.HoldsOnDomain _ _ _ _ rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.body
  intro env hc t hF
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨k, hk⟩ := exists_integer_of_int (hc _ (.head _))
  have hh : ∀ᶠ v in 𝓝 t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAtIntegralQuadrupledOrder.varyingVariables
      (Function.update env "x" v) transferRule.body := by
    filter_upwards [hF] with v hv
    refine ⟨hv, ?_⟩
    have hfx : (PowerExtension.complexWithHeads E).powDefined (env "f" * v) (env "m") := hv.1.1.2.2.resolve_left (fun H => Bool.false_ne_true H.1)
    have he : 4 * env "p" = (k : ℂ) := hk
    refine ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, .inr ?_⟩⟩
    change (PowerExtension.complexWithHeads E).powDefined (env "f" * v) (4 * env "p")
    rw [he]
    exact L.pow.int_defined _ k (L.pow.ne_zero _ _ hfx)
  obtain ⟨hI, hR⟩ := h env hc t hh
  refine ⟨hI, fun Φ hΦ => ?_⟩
  obtain ⟨hd, hder⟩ := hR Φ hΦ
  refine ⟨hd, ?_⟩
  simpa only [transferRule, evalWithPowers, Int.cast_zero, zero_mul, add_zero] using hder

end OSR.Rubi
